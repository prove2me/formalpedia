-- Prove2me | solution 1 for NestedLogitFPTAS.eq_4
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T12:41:54.180481+00:00
-- url     : https://prove2.me/submissions/01f25372-41dc-4caa-92c0-03a63315aa60

import Mathlib
import Definitions.hex_66.hex_43.Def_NestedLogitFPTAS_Model
import Definitions.hex_39.hex_fd.Def_NestedLogitFPTAS_Grids
import Definitions.hex_56.hex_1f.Def_NestedLogitFPTAS_SingleNest
import Definitions.hex_1b.hex_38.Def_NestedLogitFPTAS_Program

open Classical NestedLogitFPTAS CapacitatedAssort.General

namespace EqFour

variable {α β : Type} {n M : ℕ}

-- A computation returns the same value at every initial operation count.
private def Gives (x : Work α) (a : α) : Prop := ∀ s, (x.run s).1 = a

private theorem yp (a : α) : Gives (pure a) a := fun _ => rfl

private theorem yb {x : Work α} {a : α} {f : α → Work β} {b : β}
    (hx : Gives x a) (hf : Gives (f a) b) : Gives (x >>= f) b := by
  intro s
  change ((f (x.run s).1).run (x.run s).2).1 = b
  rw [hx, hf]

private theorem yc {c : ℕ} {f : Unit → Work α} {a : α}
    (h : Gives (f ()) a) : Gives (charge c >>= f) a :=
  yb (a := ()) (fun _ => rfl) h

private theorem yloop (g : β → α → β) {f : α → β → Work (ForInStep β)}
    (h : ∀ i b, Gives (f i b) (.yield (g b i))) (l : List α) (b : β) :
    Gives (forIn l b f) (l.foldl g b) := by
  induction l generalizing b with
  | nil => rw [List.forIn_nil]; exact yp _
  | cons i l ih =>
    rw [List.forIn_cons, List.foldl_cons]
    exact yb (h i b) (ih _)

private theorem ytab {f : Fin n → Work α} (g : Fin n → α) (h : ∀ i, Gives (f i) (g i)) :
    Gives (tabulate n f) (Array.ofFn g) := by
  unfold tabulate
  refine yc (yb (yloop (fun (a : Array α) i => a.push (g i)) ?_ _ _) ?_)
  · intro i a
    exact yc (yb (h i) (yc (yp _)))
  · rw [List.foldl_push_eq_append, ← List.ofFn_eq_map]
    have he : #[] ++ (List.ofFn g).toArray = Array.ofFn g := by
      apply Array.toList_inj.mp
      simp
    rw [he]
    exact yp _

private theorem atFn [Inhabited α] (g : Fin n → α) {i : ℕ} (hi : i < n) :
    (Array.ofFn g)[i]! = g ⟨i, hi⟩ := by
  rw [getElem!_pos _ _ (by simpa using hi), Array.getElem_ofFn]

private theorem atVal [Inhabited α] (g : Fin n → α) (i : Fin n) :
    (Array.ofFn g)[i.val]! = g i := atFn _ i.isLt

-- Correctness of preprocessing.
private theorem ybucket (I : Instance n M) : Gives (bucket I) (Array.ofFn I.nestList) := by
  let step := fun (a : Array (List (Fin n))) (i : Fin n) =>
    a.modify (I.nest i).val (i :: ·)
  have hb (l : List (Fin n)) :
      l.foldr (fun i a => step a i) (Array.replicate M []) =
        Array.ofFn (fun m => l.filter (fun i => I.nest i = m)) := by
    induction l with
    | nil =>
      apply Array.ext (by simp)
      intro i hi hi'
      simp
    | cons i l ih =>
      rw [List.foldr_cons, ih]
      unfold step
      apply Array.ext (by simp)
      intro j hj hj'
      rw [Array.getElem_modify, Array.getElem_ofFn, Array.getElem_ofFn, List.filter_cons]
      simp [Fin.ext_iff]
  unfold bucket
  refine yc (yb (yloop step (fun _ _ => yc (yp _)) _ _) ?_)
  rw [List.foldl_reverse, hb]
  exact yp _

private theorem yfold (op : ℝ → ℝ → ℝ) (l : List α) (f : α → ℝ) (a : ℝ) :
    Gives (foldLoop op l f a) (l.foldl (fun b i => op b (f i)) a) := by
  unfold foldLoop
  exact yb (yloop (fun b i => op b (f i)) (fun _ _ => yc (yp _)) _ _) (yp _)

private theorem foldMax (l : List α) (f : α → ℝ) (a r : ℝ) :
    l.foldl (fun b i => max b (f i)) a ≤ r ↔ a ≤ r ∧ ∀ i ∈ l, f i ≤ r := by
  induction l generalizing a with
  | nil => simp
  | cons i l ih => rw [List.foldl_cons, ih, max_le_iff, List.forall_mem_cons, and_assoc]

private theorem foldMin (l : List α) (f : α → ℝ) (a r : ℝ) :
    r ≤ l.foldl (fun b i => min b (f i)) a ↔ r ≤ a ∧ ∀ i ∈ l, r ≤ f i := by
  induction l generalizing a with
  | nil => simp
  | cons i l ih => rw [List.foldl_cons, ih, le_min_iff, List.forall_mem_cons, and_assoc]

private theorem ymax [DecidableEq α] (l : List α) (f : α → ℝ) :
    Gives (maxLoop l f) (maxOn l.toFinset f) := by
  cases l with
  | nil => simp [maxLoop, NestedLogitFPTAS.maxOn]; exact yp _
  | cons i l =>
    have hn : (i :: l).toFinset.Nonempty := ⟨i, by simp⟩
    have he : l.foldl (fun b j => max b (f j)) (f i) = maxOn (i :: l).toFinset f := by
      apply eq_of_forall_ge_iff
      intro r
      rw [foldMax, NestedLogitFPTAS.maxOn, dif_pos hn, Finset.sup'_le_iff]
      simp only [List.mem_toFinset, List.forall_mem_cons]
    rw [← he]
    exact yfold _ _ _ _

private theorem ymin [DecidableEq α] (l : List α) (f : α → ℝ) :
    Gives (minLoop l f) (minOn l.toFinset f) := by
  cases l with
  | nil => simp [minLoop, NestedLogitFPTAS.minOn]; exact yp _
  | cons i l =>
    have hn : (i :: l).toFinset.Nonempty := ⟨i, by simp⟩
    have he : l.foldl (fun b j => min b (f j)) (f i) = minOn (i :: l).toFinset f := by
      apply eq_of_forall_le_iff
      intro r
      rw [foldMin, NestedLogitFPTAS.minOn, dif_pos hn, Finset.le_inf'_iff]
      simp only [List.mem_toFinset, List.forall_mem_cons]
    rw [← he]
    exact yfold _ _ _ _

private theorem ymax1 (hM : 0 < M) (f : Fin M → ℝ) :
    Gives (foldLoop max (List.finRange M) f 1) (max (maxOn Finset.univ f) 1) := by
  have hn : (Finset.univ : Finset (Fin M)).Nonempty := ⟨⟨0,hM⟩, by simp⟩
  have he : (List.finRange M).foldl (fun b i => max b (f i)) 1 =
      max (maxOn Finset.univ f) 1 := by
    apply eq_of_forall_ge_iff
    intro r
    rw [foldMax, max_le_iff, NestedLogitFPTAS.maxOn, dif_pos hn, Finset.sup'_le_iff]
    simp [and_comm]
  rw [← he]
  exact yfold _ _ _ _

private theorem ymin1 (hM : 0 < M) (f : Fin M → ℝ) :
    Gives (foldLoop min (List.finRange M) f 1) (min (minOn Finset.univ f) 1) := by
  have hn : (Finset.univ : Finset (Fin M)).Nonempty := ⟨⟨0,hM⟩, by simp⟩
  have he : (List.finRange M).foldl (fun b i => min b (f i)) 1 =
      min (minOn Finset.univ f) 1 := by
    apply eq_of_forall_le_iff
    intro r
    rw [foldMin, le_min_iff, NestedLogitFPTAS.minOn, dif_pos hn, Finset.le_inf'_iff]
    simp [and_comm]
  rw [← he]
  exact yfold _ _ _ _

private theorem nestElems (I : Instance n M) (m : Fin M) :
    (I.nestList m).toFinset = I.nestSet m := by
  ext
  simp [Instance.nestList, Instance.nestSet]

private theorem nestNodup (I : Instance n M) (m : Fin M) : (I.nestList m).Nodup :=
  (List.nodup_finRange _).filter _

private theorem ysum (I : Instance n M) (m : Fin M) :
    Gives (foldLoop (· + ·) (I.nestList m) I.w 0) (∑ i ∈ I.nestSet m, I.w i) := by
  have h (l : List (Fin n)) (a : ℝ) :
      l.foldl (fun b i => b + I.w i) a = a + (l.map I.w).sum := by
    induction l generalizing a with
    | nil => simp
    | cons i l ih => simp [ih, add_assoc]
  rw [← nestElems, List.sum_toFinset _ (nestNodup I m), ← zero_add (List.sum _), ← h]
  exact yfold _ _ _ _

private theorem ygeom (b x : ℝ) (last : ℕ) (g : ℕ → ℝ) (h0 : g 0 = 0)
    (hs : ∀ i, g (i + 1) = b ^ i * x) :
    Gives (geomGrid b x last) (Array.ofFn (fun i : Fin (last + 2) => g i.val)) := by
  let step := fun (p : Array ℝ × ℝ) (_ : ℕ) => (p.1.push p.2, p.2 * b)
  have h (j : ℕ) : (List.range j).foldl step (#[0], x) =
      (Array.ofFn (fun i : Fin (j+1) => g i.val), b^j * x) := by
    induction j with
    | zero =>
      simp only [List.range_zero, List.foldl_nil, pow_zero, one_mul, Prod.mk.injEq, and_true]
      apply Array.ext (by simp)
      intro i hi hi'
      have : i = 0 := by simpa using hi
      subst i
      simp [h0]
    | succ j ih =>
      rw [List.range_succ, List.foldl_append, ih, List.foldl_cons, List.foldl_nil]
      refine Prod.ext ?_ ?_
      · apply Array.ext (by simp [step])
        intro i hi hi'
        simp only [step, Array.getElem_push, Array.size_ofFn, Array.getElem_ofFn]
        split
        · rfl
        · have he : i = j+1 := by simp at hi'; omega
          exact (he ▸ hs j).symm
      · change b ^ j * x * b = b ^ (j+1) * x
        rw [pow_succ, mul_right_comm]
  unfold geomGrid
  refine yb (yloop step (fun _ _ => yc (yp _)) _ _) ?_
  rw [h]
  exact yp _

private noncomputable def params (I : Instance n M) (ε : ℝ) : Params n :=
  ⟨I.deltaOmega ε, I.deltaRho ε,
    Array.ofFn (fun p : Fin (I.Pomega ε + 2) => I.omegaAt ε p.val),
    Array.ofFn (fun q : Fin (I.Qrho ε + 2) => I.rhoAt ε q.val),
    Array.ofFn I.nestList⟩

private theorem prepared_eq (I : Instance n M) (hI : I.Standing) (ε : ℝ) :
    I.prepared ε = params I ε := by
  let total := fun m => I.w0n m + ∑ i ∈ I.nestSet m, I.w i
  let small := fun m => minOn (I.nestSet m) I.w
  have hm (m : Fin M) : (I.nestSet m).Nonempty := by
    obtain ⟨i, hi⟩ := hI.surj m
    exact ⟨i, by simp [Instance.nestSet, hi]⟩
  have htotal (m : Fin M) : I.wplus m (I.nestSet m) = total m := by
    rw [Instance.wplus, if_pos (hm m)]
  have hw : Gives (geomGrid (1 + I.xiOmega ε) (I.wDown ^ I.gammaPlus) (I.Pomega ε))
      (params I ε).Dω :=
    ygeom _ _ _ (I.omegaAt ε) rfl (fun _ => rfl)
  have hr : Gives (geomGrid (1 + I.xiRho ε) (I.Lrho ε) (I.Qrho ε))
      (params I ε).Dρ :=
    ygeom _ _ _ (I.rhoAt ε) rfl (fun _ => rfl)
  have hp : Gives (prepare I ε) (params I ε) := by
    unfold prepare
    refine yc (yb (ybucket I) ?_)
    refine yb (ymax1 hI.pos_M I.γ) ?_
    refine yb (ymin1 hI.pos_M I.γ) ?_
    refine yb (ytab total ?_) ?_
    · intro m
      rw [atVal]
      exact yc (yb (ysum I m) (yc (yp _)))
    refine yb (ytab small ?_) ?_
    · intro m
      rw [atVal]
      apply yc
      simpa only [nestElems, small] using ymin (I.nestList m) I.w
    simp only [atVal]
    refine yb (ymax1 hI.pos_M total) ?_
    refine yb (ymin1 hI.pos_M (fun m => I.w0n m + small m)) ?_
    refine yb (ymax (List.finRange n) I.r) ?_
    refine yb (ymin (List.finRange n) I.r) ?_
    refine yb (ymin (List.finRange M) (fun m => small m / total m)) ?_
    have hpi : minOn Finset.univ (fun m => small m / total m) = I.piMin := by
      simp only [Instance.piMin, htotal, small]
    simp only [List.toFinset_finRange, hpi]
    exact yc (yb hw (yb hr (yp _)))
  exact hp 0

-- Value specifications for computations whose precise witnesses may be arbitrary.
private def Returns (x : Work α) (P : α → Prop) : Prop := ∃ a, Gives x a ∧ P a

private theorem rp {a : α} {P : α → Prop} (h : P a) : Returns (pure a) P :=
  ⟨a, yp _, h⟩

private theorem rb {x : Work α} {f : α → Work β} {P : α → Prop} {Q : β → Prop}
    (hx : Returns x P) (hf : ∀ a, P a → Returns (f a) Q) : Returns (x >>= f) Q := by
  obtain ⟨a, ha, h⟩ := hx
  obtain ⟨b, hb, h'⟩ := hf a h
  exact ⟨b, yb ha hb, h'⟩

private theorem rc {c : ℕ} {f : Unit → Work α} {P : α → Prop}
    (h : Returns (f ()) P) : Returns (charge c >>= f) P := by
  obtain ⟨a, ha, h'⟩ := h
  exact ⟨a, yc ha, h'⟩

private theorem rtab [Inhabited α] {f : Fin n → Work α} (P : ℕ → α → Prop)
    (h : ∀ i, Returns (f i) (P i.val)) :
    Returns (tabulate n f) (fun a => ∀ i, i < n → P i a[i]!) := by
  unfold Returns at h
  choose g hg hg' using h
  refine ⟨_, ytab g hg, ?_⟩
  intro i hi
  rw [atFn _ hi]
  exact hg' ⟨i, hi⟩

private theorem rloop (P : List α → β → Prop) {l : List α} {b : β}
    {f : α → β → Work (ForInStep β)} (h : P l b)
    (step : ∀ i ∈ l, ∀ t a, P (i :: t) a →
      ∃ c, Gives (f i a) (.yield c) ∧ P t c) :
    Returns (forIn l b f) (P []) := by
  induction l generalizing b with
  | nil => rw [List.forIn_nil]; exact rp h
  | cons i l ih =>
    obtain ⟨c, hc, hc'⟩ := step i (by simp) l b h
    obtain ⟨d, hd, hd'⟩ := ih hc' (fun j hj => step j (List.mem_cons_of_mem _ hj))
    rw [List.forIn_cons]
    exact ⟨d, yb hc hd, hd'⟩

-- A finite single-nest cell has its witness's cost; its witness avoids unread items.
private def Good (I : Instance n M) (l : List (Fin n)) (a : Cell n) : Prop :=
  a.val = ⊤ ∨ (a.val = ↑(I.cost a.wit.toFinset) ∧ ∀ i ∈ l, i ∉ a.wit)

private def PairOK (I : Instance n M) (l : List (Fin n)) (e : GCell n) : Prop :=
  Good I l e.all ∧ Good I l e.nonempty

private def TableOK (I : Instance n M) (l : List (Fin n)) (u v : ℕ) (G : GTable n) : Prop :=
  ∀ p, p < u + 1 → ∀ q, q < v + 1 → PairOK I l (G[p]!)[q]!

private theorem goodEmpty (I : Instance n M) (l : List (Fin n)) :
    Good I l ⟨0, []⟩ := by
  simp [Good, Instance.cost]

private theorem goodSkip {I : Instance n M} {l : List (Fin n)} {i : Fin n} {a : Cell n}
    (h : Good I (i :: l) a) : Good I l a := by
  rcases h with ht | ⟨he, hd⟩
  · exact Or.inl ht
  · exact Or.inr ⟨he, fun j hj => hd j (List.mem_cons_of_mem _ hj)⟩

private theorem goodTake {I : Instance n M} {l : List (Fin n)} {i : Fin n} {a : Cell n}
    (hi : i ∉ l) (h : Good I (i :: l) a) :
    Good I l ⟨↑(I.c i) + a.val, i :: a.wit⟩ := by
  rcases h with ht | ⟨he, hd⟩
  · exact Or.inl (by simp [ht])
  · have hf : i ∉ a.wit.toFinset := by simpa using hd i (by simp)
    refine Or.inr ⟨?_, ?_⟩
    · simp [he, Instance.cost, Finset.sum_insert hf]
    · intro j hj
      have hji : j ≠ i := by rintro rfl; contradiction
      simp [hji, hd j (List.mem_cons_of_mem _ hj)]

private theorem goodBest {I : Instance n M} {l : List (Fin n)} {a b : Cell n}
    (ha : Good I l a) (hb : Good I l b) :
    Good I l (if a.val < b.val then a else b) := by
  split <;> assumption

private theorem initOK (I : Instance n M) (l : List (Fin n)) (u v : ℕ) :
    Returns (gInit u v) (TableOK I l u v) := by
  unfold gInit TableOK
  refine rtab (fun _ a => ∀ q, q < v+1 → PairOK I l a[q]!) ?_
  intro p
  refine rtab (fun _ => PairOK I l) ?_
  intro q
  refine rc (rp ?_)
  split
  · exact ⟨goodEmpty _ _, Or.inl rfl⟩
  · exact ⟨Or.inl rfl, Or.inl rfl⟩

private theorem stepOK {I : Instance n M} {l : List (Fin n)} {i : Fin n} (hi : i ∉ l)
    {u v : ℕ} {G : GTable n} (h : TableOK I (i :: l) u v G) (w z : ℕ) :
    Returns (gStep (I.c i) i w z u v G) (TableOK I l u v) := by
  unfold gStep TableOK
  refine rtab (fun _ a => ∀ q, q < v+1 → PairOK I l a[q]!) ?_
  intro p
  refine rtab (fun _ => PairOK I l) ?_
  intro q
  refine rc (rp ?_)
  have stay := h p p.isLt q q.isLt
  have offer : Good I l
      (if w ≤ p.val ∧ z ≤ q.val then
        let prev := ((G[p.val - w]!)[q.val - z]!).all
        ⟨↑(I.c i) + prev.val, i :: prev.wit⟩
      else ⟨⊤, []⟩) := by
    split
    · exact goodTake hi (h _ (by omega) _ (by omega)).1
    · exact Or.inl rfl
  exact ⟨goodBest offer (goodSkip stay.1), goodBest offer (goodSkip stay.2)⟩

private theorem tableOK (I : Instance n M) (w z : ℝ) (u v : ℕ) (l : List (Fin n))
    (hl : l.Nodup) :
    Returns (gTable I w z u v l) (TableOK I [] u v) := by
  unfold gTable
  refine rb (initOK I l u v) ?_
  intro G hG
  refine rb (rloop (fun t A => t.Nodup ∧ TableOK I t u v A) ⟨hl, hG⟩ ?_) ?_
  · intro i _ t A hA
    obtain ⟨hi, ht⟩ := List.nodup_cons.mp hA.1
    obtain ⟨B, hb, hb'⟩ := stepOK hi hA.2 ⌊I.w i / w⌋₊ ⌊I.r i * I.w i / z⌋₊
    exact ⟨B, yc (yb hb (yp _)), ht, hb'⟩
  · exact fun _ h => rp h.2

private theorem searchOK {I : Instance n M} {u v : ℕ} {G : GTable n}
    (hG : TableOK I [] u v G) (a b c d : ℝ) :
    Returns (gSearch a b c d u v G) (Good I []) := by
  unfold gSearch
  refine rb (rloop (fun _ => Good I []) (Or.inl rfl) ?_) (fun _ h => rp h)
  intro p hp _ best hb
  have hs : ∀ q ∈ List.range (v+1), Good I [] ((G[p]!)[q]!).nonempty :=
    fun q hq => (hG p (List.mem_range.mp hp) q (List.mem_range.mp hq)).2
  let step := fun (e : Cell n) (q : ℕ) =>
    if a ≤ (p : ℝ) ∧ (p : ℝ) ≤ b ∧ c ≤ (q : ℝ) ∧ (q : ℝ) ≤ d then
      let t := ((G[p]!)[q]!).nonempty
      if t.val < e.val then t else e
    else e
  have hg : ∀ l : List ℕ, (∀ q ∈ l, Good I [] ((G[p]!)[q]!).nonempty) →
      ∀ e, Good I [] e → Good I [] (l.foldl step e) := by
    intro l
    induction l with
    | nil => exact fun _ _ h => h
    | cons q l ih =>
      intro ht e he
      rw [List.foldl_cons]
      apply ih (fun j hj => ht j (List.mem_cons_of_mem _ hj))
      unfold step
      split
      · exact goodBest (ht q (by simp)) he
      · exact he
  refine ⟨_, yc (yb (yloop step ?_ _ _) (yp _)), hg _ hs best hb⟩
  intro q e
  apply yc
  dsimp only [step]
  split
  · split <;> exact yp _
  · exact yp _

private theorem singleOK (I : Instance n M) (x y : ℝ) (k : Fin M) (a b : ℝ) :
    Returns (singleNest I x y (I.nestList k) k a b) (Good I []) := by
  unfold singleNest
  apply rc
  dsimp only
  split
  · exact rp (goodEmpty _ _)
  · split
    · exact rp (Or.inl rfl)
    · refine rc (rb (tableOK I _ _ _ _ _ (nestNodup I k)) ?_)
      exact fun _ h => searchOK h _ _ _ _

private theorem ysingle (I : Instance n M) (x y : ℝ) (k : Fin M) (a b : ℝ) :
    Gives (singleNest I x y (I.nestList k) k a b) (I.Acell x y k a b) ∧
    (I.Acell x y k a b).val = I.Acost x y k a b := by
  obtain ⟨e, he, he'⟩ := singleOK I x y k a b
  have h : I.Acell x y k a b = e := he 0
  unfold Instance.Acost Instance.Aset
  rw [h]
  refine ⟨he, ?_⟩
  by_cases ht : e.val = ⊤
  · rw [if_pos ht]; exact ht
  · rw [if_neg ht]; exact (he'.resolve_left ht).1

-- Characterize the minimum by its lower bounds. One loop conjoins all the
-- lower-bound conditions of its iterations with that of the initial value.
private def Minimum (a : Entry n) (Q : WithTop ℝ → Prop) (e : Entry n) : Prop :=
  ∀ z, z ≤ e.val ↔ z ≤ a.val ∧ Q z

private def Update (x : Work (ForInStep (Entry n))) (a : Entry n) (Q : WithTop ℝ → Prop) :
    Prop := ∃ e, Gives x (.yield e) ∧ Minimum a Q e

private theorem updateBind {x : Work α} {v : α} {f : α → Work (ForInStep (Entry n))}
    {a : Entry n} {Q : WithTop ℝ → Prop} (h : Gives x v) (h' : Update (f v) a Q) :
    Update (x >>= f) a Q := by
  obtain ⟨e, he, he'⟩ := h'
  exact ⟨e, yb h he, he'⟩

private theorem minRange (Q : ℕ → WithTop ℝ → Prop) {r : ℕ} {a : Entry n}
    {f : ℕ → Entry n → Work (ForInStep (Entry n))} (h : ∀ i e, Update (f i e) e (Q i)) :
    Returns (forIn (List.range r) a f) (Minimum a (fun z => ∀ i < r, Q i z)) := by
  have aux (l : List ℕ) (b : Entry n) :
      Returns (forIn l b f) (Minimum b (fun z => ∀ i ∈ l, Q i z)) := by
    induction l generalizing b with
    | nil =>
      rw [List.forIn_nil]
      exact rp (by simp [Minimum])
    | cons i l ih =>
      obtain ⟨c, hc, hc'⟩ := h i b
      obtain ⟨d, hd, hd'⟩ := ih c
      rw [List.forIn_cons]
      refine ⟨d, yb hc hd, ?_⟩
      intro z
      simp only [hd' z, hc' z, List.forall_mem_cons, and_assoc]
  simpa only [List.mem_range] using aux (List.range r) a

private theorem innerRange (Q : ℕ → WithTop ℝ → Prop) {r c : ℕ} {a : Entry n}
    {f : ℕ → Entry n → Work (ForInStep (Entry n))} (h : ∀ i e, Update (f i e) e (Q i)) :
    Update (do charge c; let e ← forIn (List.range r) a f; pure (.yield e))
      a (fun z => ∀ i < r, Q i z) := by
  obtain ⟨e, he, he'⟩ := minRange (r := r) (a := a) Q h
  exact ⟨e, yc (yb he (yp _)), he'⟩

private def candidate (I : Instance n M) (P : Params n) (k : Fin M)
    (ω ρ : ℝ) (next : Row n) (s t u v : ℕ) (z : WithTop ℝ) : Prop :=
  P.Dω[s]! + P.Dω[t]! ≤ ω ∧ ρ ≤ P.Dρ[u]! + P.Dρ[v]! →
    z ≤ I.Acost P.δω P.δρ k P.Dω[s]! P.Dρ[u]! + ((next[t]!)[v]!).val

private def StateOK (I : Instance n M) (P : Params n) (k : Fin M)
    (ω ρ : ℝ) (next : Row n) (e : Entry n) : Prop :=
  ∀ z, z ≤ e.val ↔ ∀ s < P.Dω.size, ∀ t < P.Dω.size, ∀ u < P.Dρ.size, ∀ v < P.Dρ.size,
    candidate I P k ω ρ next s t u v z

private theorem stateOK (I : Instance n M) (P : Params n) (hn : P.nests = Array.ofFn I.nestList)
    (k : Fin M) (ω ρ : ℝ) (next : Row n) :
    Returns (dpState I P k ω ρ next) (StateOK I P k ω ρ next) := by
  let Q := candidate I P k ω ρ next
  unfold dpState
  refine rb (minRange (fun s z => ∀ t < P.Dω.size, ∀ u < P.Dρ.size, ∀ v < P.Dρ.size,
      Q s t u v z) ?_) ?_
  · intro s _
    refine innerRange (fun t z => ∀ u < P.Dρ.size, ∀ v < P.Dρ.size, Q s t u v z) ?_
    intro t _
    refine innerRange (fun u z => ∀ v < P.Dρ.size, Q s t u v z) ?_
    intro u _
    refine innerRange (Q s t u) ?_
    intro v best
    refine updateBind (v := ()) (fun _ => rfl) ?_
    dsimp only
    split
    next h =>
      rw [hn, atVal]
      have hs := ysingle I P.δω P.δρ k P.Dω[s]! P.Dρ[u]!
      refine updateBind (v := ()) (fun _ => rfl) (updateBind hs.1 ?_)
      refine updateBind (v := ()) (fun _ => rfl) ?_
      rw [hs.2]
      split
      next hlt =>
        refine ⟨_, yp _, ?_⟩
        intro z
        simp only [Q, candidate, h, true_and, true_implies]
        exact ⟨fun hz => ⟨hz.trans hlt.le, hz⟩, And.right⟩
      next hlt =>
        refine ⟨_, yp _, ?_⟩
        intro z
        simp only [Q, candidate, h, true_and, true_implies]
        exact ⟨fun hz => ⟨hz, hz.trans (le_of_not_gt hlt)⟩, And.left⟩
    next h =>
      refine ⟨_, yp _, ?_⟩
      intro z
      simp only [Q, candidate, h, false_implies, and_true]
  · intro e he
    apply rp
    intro z
    simpa only [le_top, true_and] using he z

private def Terminal (P : Params n) (row : Row n) : Prop :=
  ∀ p, p < P.Dω.size → ∀ q, q < P.Dρ.size →
    ((row[p]!)[q]!).val = if p = 0 ∧ q = 0 then 0 else ⊤

private def RowOK (I : Instance n M) (P : Params n) (k : Fin M) (next row : Row n) : Prop :=
  ∀ p, p < P.Dω.size → ∀ q, q < P.Dρ.size →
    StateOK I P k P.Dω[p]! P.Dρ[q]! next (row[p]!)[q]!

private theorem terminalOK (P : Params n) : Returns (terminalRow P) (Terminal P) := by
  unfold terminalRow Terminal
  refine rtab (fun p (a : Array (Entry n)) => ∀ q, q < P.Dρ.size →
    a[q]!.val = if p = 0 ∧ q = 0 then 0 else ⊤) ?_
  intro p
  refine rtab (fun q (e : Entry n) => e.val = if p.val = 0 ∧ q = 0 then 0 else ⊤) ?_
  intro q
  refine rc (rp ?_)
  split <;> rfl

private theorem rowOK (I : Instance n M) (P : Params n) (hn : P.nests = Array.ofFn I.nestList)
    (k : Fin M) (next : Row n) : Returns (dpRow I P k next) (RowOK I P k next) := by
  unfold dpRow RowOK
  refine rtab (fun p a => ∀ q, q < P.Dρ.size →
    StateOK I P k P.Dω[p]! P.Dρ[q]! next a[q]!) ?_
  intro p
  refine rtab (fun q => StateOK I P k P.Dω[p.val]! P.Dρ[q]! next) ?_
  exact fun q => rc (stateOK I P hn k _ _ next)

-- A suffix of nests gives the rows for that suffix, followed by the terminal row.
private def RowsOK (I : Instance n M) (P : Params n) (l : List (Fin M))
    (rows : List (Row n)) : Prop :=
  Terminal P (rows.getD l.length #[]) ∧
    ∀ i (hi : i < l.length), RowOK I P l[i] (rows.getD (i+1) #[]) (rows.getD i #[])

private theorem dpOK (I : Instance n M) (P : Params n) (hn : P.nests = Array.ofFn I.nestList) :
    Returns (dpTable I P) (RowsOK I P (List.finRange M)) := by
  have hb := rowOK I P hn
  unfold Returns at hb
  choose build hbuild good using hb
  let step := fun (rows : List (Row n)) k => build k (rows.headD #[]) :: rows
  unfold dpTable
  refine rb (terminalOK P) ?_
  intro last ht
  have hs (l : List (Fin M)) : RowsOK I P l (l.foldr (fun k a => step a k) [last]) := by
    induction l with
    | nil => exact ⟨ht, fun i hi => (Nat.not_lt_zero _ hi).elim⟩
    | cons k l ih =>
      rw [List.foldr_cons]
      constructor
      · exact ih.1
      · intro i hi
        cases i with
        | zero =>
          simp only [step, List.getElem_cons_zero, List.getD_cons_succ,
            ← List.headD_eq_getD]
          exact good _ _
        | succ i =>
          exact ih.2 i (Nat.lt_of_succ_lt_succ hi)
  refine ⟨_, yb (yloop step ?_ _ _) (yp _), ?_⟩
  · intro k a
    refine yc (yb (hbuild k (a.headD #[])) ?_)
    exact yp _
  · rw [List.foldl_reverse]
    exact hs _

private theorem rowsOK (I : Instance n M) (hI : I.Standing) (ε : ℝ) :
    Terminal (params I ε) ((I.rows ε).getD M #[]) ∧
      ∀ k : Fin M, RowOK I (params I ε) k
        ((I.rows ε).getD (k.val + 1) #[]) ((I.rows ε).getD k.val #[]) := by
  obtain ⟨rows, h, ht, hs⟩ := dpOK I (params I ε) rfl
  unfold Instance.rows
  rw [prepared_eq I hI ε, h]
  rw [List.length_finRange] at ht
  refine ⟨ht, ?_⟩
  intro k
  have hh := hs k.val (by simp)
  rw [List.getElem_finRange] at hh
  exact hh

end EqFour

open EqFour

theorem solution {n M : ℕ} (I : Instance n M) (hI : I.Standing) {ε : ℝ} (hε : 0 < ε) :
    (∀ p q, p < I.Pomega ε + 2 → q < I.Qrho ε + 2 →
      I.Ftilde ε M p q = if p = 0 ∧ q = 0 then 0 else ⊤) ∧
    (∀ (k : Fin M) (p q : ℕ), p < I.Pomega ε + 2 → q < I.Qrho ε + 2 →
      I.Ftilde ε k p q =
        (((Finset.range (I.Pomega ε + 2) ×ˢ Finset.range (I.Pomega ε + 2)) ×ˢ
            (Finset.range (I.Qrho ε + 2) ×ˢ Finset.range (I.Qrho ε + 2))).filter
          (fun x => I.omegaAt ε x.1.1 + I.omegaAt ε x.1.2 ≤ I.omegaAt ε p ∧
            I.rhoAt ε q ≤ I.rhoAt ε x.2.1 + I.rhoAt ε x.2.2)).inf
          (fun x => I.Acost (I.deltaOmega ε) (I.deltaRho ε) k
              (I.omegaAt ε x.1.1) (I.rhoAt ε x.2.1) +
            I.Ftilde ε (k.val + 1) x.1.2 x.2.2)) := by
  clear hε
  obtain ⟨ht, hs⟩ := rowsOK I hI ε
  simp only [Terminal, RowOK, StateOK, candidate, params, Array.size_ofFn] at ht hs
  constructor
  · exact fun p q hp hq => ht p hp q hq
  intro k p q hp hq
  apply eq_of_forall_le_iff
  intro z
  refine (hs k p hp q hq z).trans ?_
  simp only [Finset.le_inf_iff, Prod.forall, Finset.mem_filter, Finset.mem_product,
    Finset.mem_range, and_imp]
  constructor
  · intro h s t u v h₁ h₂ h₃ h₄ hw hr
    have he := h s h₁ t h₂ u h₃ v h₄
    simp only [atFn _ hp, atFn _ hq, atFn _ h₁, atFn _ h₂, atFn _ h₃, atFn _ h₄] at he
    exact he hw hr
  · intro h s h₁ t h₂ u h₃ v h₄
    simp only [atFn _ hp, atFn _ hq, atFn _ h₁, atFn _ h₂, atFn _ h₃, atFn _ h₄]
    exact fun hw hr => h s t u v h₁ h₂ h₃ h₄ hw hr
