-- Prove2me | solution 1 for HardyFLocal.clumping_computes_probabilities
-- status  : ACCEPTED   (prove)
-- author  : @Brian Carpenter
-- created : 2026-12-15T01:49:52.516015+00:00
-- url     : https://prove2.me/submissions/e5b47986-4b89-4aeb-be83-22b0fff7e15e

import Definitions.hex_0e.hex_fb.Def_HardyFLocal_ClumpCausaloid
import Theorems.hex_d3.hex_45.Thm_HardyFLocal_clump_coordinate_equivalence
import Theorems.hex_f9.hex_1a.Thm_HardyFLocal_clumping_from_product_experiments
import Theorems.hex_93.hex_a2.Thm_HardyFLocal_product_lattice_trace
import Theorems.hex_b8.hex_23.Thm_HardyFLocal_separated_wire_clump_expansion

open HardyFLocal HardyCausaloid
namespace ClumpRouting
private theorem split_flags {V : Type} (p : V → Bool) (xs : List V) :
    (xs.splitOnP p).length = (xs.filter p).length + 1 ∧
    ∀ c ∈ xs.splitOnP p, ∀ x ∈ c, p x = false := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨u,us,h⟩ := List.exists_cons_of_ne_nil (List.splitOnP_ne_nil p xs)
    rw [h] at ih
    rw [List.splitOnP_cons_eq_if_modifyHead,h]
    by_cases hx : p x <;> simp_all [List.modifyHead,Nat.add_assoc] <;> exact ih.2.2
private def merge {V : Type} : List (List V × List V) → List V × List (List V × List V)
  | [] => ([],[])
  | (c,g)::bs =>
    let (pre,ts) := merge bs
    if c.isEmpty then (g++pre,ts) else ([],(c,g++pre)::ts)
private theorem merge_spec {V : Type} (p : V → Bool) (ps : List (List V × List V))
    (hg : ∀ z ∈ ps, ∀ x ∈ z.2, p x = true) :
    (merge ps).1 ++ (merge ps).2.flatMap (fun z => z.1 ++ z.2) = ps.flatMap (fun z => z.1 ++ z.2) ∧
    (merge ps).2.map Prod.fst = (ps.map Prod.fst).filter (fun c => !c.isEmpty) ∧
    (∀ x ∈ (merge ps).1, p x = true) ∧ (∀ z ∈ (merge ps).2, ∀ x ∈ z.2, p x = true) := by
  induction ps with
  | nil => simp [merge]
  | cons z ps ih =>
    obtain ⟨c,g⟩ := z
    have head := hg _ List.mem_cons_self
    obtain ⟨flat,runs,lead,rest⟩ := ih (fun z hz => hg z (List.mem_cons_of_mem _ hz))
    cases c <;> simp_all [merge,List.append_assoc] <;> exact ⟨fun x h => h.elim (head x) (lead x),rest⟩
private theorem partition {V : Type} (p : V → Bool) (xs : List V) :
    ∃ (pre : List V) (bs : List (List V × List V)),
      xs = pre ++ bs.flatMap (fun z => z.1 ++ z.2) ∧
      bs.map Prod.fst = (xs.splitOnP p).filter (fun c => !c.isEmpty) ∧
      (∀ x ∈ pre, p x = true) ∧ (∀ z ∈ bs, ∀ x ∈ z.2, p x = true) := by
  let cs := xs.splitOnP p
  let gs := (xs.filter p).map (fun x => [x]) ++ [[]]
  have same : cs.length = gs.length := by simpa [cs,gs] using (split_flags p xs).1
  let ps := cs.zip gs
  have fst : ps.map Prod.fst = cs := List.map_fst_zip (by omega)
  have snd : ps.map Prod.snd = gs := List.map_snd_zip (by omega)
  have legal : ∀ z ∈ ps, ∀ x ∈ z.2, p x = true := by
    intro z hz x hx
    have mem : z.2 ∈ gs := snd ▸ List.mem_map_of_mem (f := Prod.snd) hz
    rcases List.mem_append.mp mem with h|h
    · obtain ⟨y,hy,eq⟩ := List.mem_map.mp h
      rw [← eq,List.mem_singleton] at hx
      exact hx ▸ (List.mem_filter.mp hy).2
    · simp only [List.mem_singleton] at h
      simp [h] at hx
  obtain ⟨flat,runs,lead,rest⟩ := merge_spec p ps legal
  refine ⟨(merge ps).1,(merge ps).2,?_,by simpa [fst,cs] using runs,lead,rest⟩
  rw [flat]
  have eq := List.splitOnP_spec (p := p) xs
  unfold ps
  rw [List.flatMap_def,List.map_zip_eq_zipWith]
  exact eq.symm

private theorem indexed {V : Type} (p : V → Bool) (xs : List V) :
    let cs := (xs.splitOnP p).filter (fun c => !c.isEmpty)
    ∃ (pre : List V) (gap : Fin cs.length → List V),
      xs = pre ++ (List.finRange cs.length).flatMap (fun i => cs[i.val] ++ gap i) ∧
      (∀ x ∈ pre, p x = true) ∧ (∀ i, ∀ x ∈ gap i, p x = true) := by
  obtain ⟨pre,bs,h,eq,a,b⟩ := partition p xs
  let P (cs : List (List V)) : Prop := ∃ (pre : List V) (gap : Fin cs.length → List V),
      xs = pre ++ (List.finRange cs.length).flatMap (fun i => cs[i.val] ++ gap i) ∧
      (∀ x ∈ pre, p x = true) ∧ (∀ i, ∀ x ∈ gap i, p x = true)
  change P _
  rw [← eq]
  dsimp only [P]
  let item (i : Fin (bs.map Prod.fst).length) := bs[i.val]'(by simpa using i.isLt)
  refine ⟨pre,fun i => (item i).2,?_,a,fun i => b (item i) (List.getElem_mem _)⟩
  rw [h]
  congr 1
  simp only [List.length_map,List.getElem_map,item,List.flatMap_def,← List.ofFn_eq_map]
  congr 1
  apply List.ext_getElem <;> simp

private abbrev Idx {m n : ℕ} (O : Finset (X m n)) (q : Q m n) := Fin (clumps O q).length
private def runAt {m n : ℕ} (O : Finset (X m n)) (q : Q m n) (i : Idx O q) := (clumps O q)[i.val]
private theorem run_mem {m n : ℕ} (O : Finset (X m n)) (q : Q m n) (i : Idx O q) :
    runAt O q i ∈ clumps O q := List.getElem_mem _
private theorem nonempty {m n : ℕ} (O : Finset (X m n)) (q : Q m n) (i : Idx O q) :
    runAt O q i ≠ [] := by
  obtain ⟨_,ne⟩ := List.mem_filter.mp (run_mem O q i)
  intro h; simp [h] at ne
private def hd {m n : ℕ} (O : Finset (X m n)) (q : Q m n) (i : Idx O q) :=
  (runAt O q i).head (nonempty O q i)
private theorem hd_mem {m n : ℕ} (O : Finset (X m n)) (q : Q m n) (i : Idx O q) :
    hd O q i ∈ runAt O q i := List.head_mem _
private theorem hopt {m n : ℕ} (O : Finset (X m n)) (q : Q m n) (i : Idx O q) :
    (runAt O q i).head? = some (hd O q i) := List.head?_eq_some_head _
private theorem inside {m n : ℕ} (O : Finset (X m n)) (q : Q m n) (i : Idx O q) :
    ∀ x ∈ runAt O q i, x ∈ O := by
  intro x hx
  have h := (split_flags (fun y : X m n => decide (y ∉ O)) (qubitVertices q)).2 _ (List.mem_filter.mp (run_mem O q i)).1 x hx
  simpa using h

private theorem has_index {m n : ℕ} (O : Finset (X m n)) (q : Q m n) (x : X m n) :
    IsClumpStart O q x ↔ ∃ i : Idx O q, hd O q i = x := by
  constructor
  · rintro ⟨c,hc,he⟩
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hc
    exact ⟨i,Option.some.inj ((hopt O q i).symm.trans he)⟩
  · rintro ⟨i,rfl⟩
    exact ⟨_,run_mem O q i,hopt O q i⟩

private theorem wireDistinct {m n : ℕ} (q : Q m n) : (qubitVertices q).Nodup := by
  cases q with
  | inl u => exact (List.nodup_finRange n).map (fun _ _ e => congrArg Prod.snd e)
  | inr v => exact (List.nodup_finRange m).map (fun _ _ e => congrArg Prod.fst e)

private theorem wire_struct {m n : ℕ} (O : Finset (X m n)) (q : Q m n) :
    (∀ (i : Idx O q), (runAt O q i).Nodup ∧ ∀ x ∈ runAt O q i, x ∈ qubitVertices q) ∧
    ∀ (i j : Idx O q) (x : X m n), x ∈ runAt O q i → x ∈ runAt O q j → i = j := by
  obtain ⟨pre,gap,h,_,_⟩ := indexed (fun x : X m n => decide (x ∉ O)) (qubitVertices q)
  change qubitVertices q = pre ++ (List.finRange _).flatMap (fun i => runAt O q i ++ gap i) at h
  have nd := wireDistinct q
  rw [h] at nd
  obtain ⟨same,sep⟩ := List.nodup_flatMap.mp (List.nodup_append.mp nd).2.1
  constructor
  · intro i
    refine ⟨(List.nodup_append.mp (same i (List.mem_finRange _))).1,?_⟩
    intro x hx
    rw [h]
    exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨i,List.mem_finRange _,List.mem_append_left _ hx⟩)
  · intro i j x hi hj
    have no (a b : Idx O q) (lt : a.val < b.val) :
        (runAt O q a ++ gap a).Disjoint (runAt O q b ++ gap b) := by
      have hh := List.pairwise_iff_getElem.mp sep a.val b.val (by simp) (by simp) lt
      simpa [Function.onFun] using hh
    rcases lt_trichotomy i.val j.val with lt|eq|gt
    · exact False.elim (List.disjoint_left.mp (no i j lt) (List.mem_append_left _ hi) (List.mem_append_left _ hj))
    · exact Fin.ext eq
    · exact False.elim (List.disjoint_left.mp (no j i gt) (List.mem_append_left _ hj) (List.mem_append_left _ hi))

private def side {m n : ℕ} : Q m n → Bool
  | .inl _ => true
  | .inr _ => false
private def atWire {m n : ℕ} (x : X m n) (b : Bool) : Q m n :=
  if b then Sum.inl x.1 else Sum.inr x.2
private theorem side_at {m n : ℕ} (x : X m n) (b : Bool) : side (atWire x b) = b := by
  cases b <;> rfl
private theorem at_side {m n : ℕ} (q : Q m n) (x : X m n) (hx : x ∈ qubitVertices q) :
    atWire x (side q) = q := by
  cases q with
  | inl u => obtain ⟨v,_,rfl⟩ := List.mem_map.mp hx; rfl
  | inr v => obtain ⟨u,_,rfl⟩ := List.mem_map.mp hx; rfl
private abbrev Start {m n : ℕ} (O : Finset (X m n)) :=
  {i : O × Bool // IsClumpStart O (atWire i.1.val i.2) i.1.val}
private def tag {m n : ℕ} (O : Finset (X m n)) (j : Σ q : Q m n, Idx O q) : Start O := by
  let x := hd O j.1 j.2
  have hx := hd_mem O j.1 j.2
  refine ⟨(⟨x,inside O j.1 j.2 _ hx⟩,side j.1),?_⟩
  change IsClumpStart O (atWire x (side j.1)) x
  rw [at_side _ _ ((wire_struct O j.1).1 j.2 |>.2 _ hx)]
  exact (has_index O _ _).2 ⟨j.2,rfl⟩

private theorem tag_bijective {m n : ℕ} (O : Finset (X m n)) : Function.Bijective (tag O) := by
  constructor
  · rintro ⟨q,i⟩ ⟨q',j⟩ eq
    have sameQ (q : Q m n) (i : Idx O q) : atWire (hd O q i) (side q) = q :=
      at_side _ _ ((wire_struct O q).1 i |>.2 _ (hd_mem O q i))
    have he := congrArg (fun t : Start O => atWire t.val.1.val t.val.2) eq
    change atWire (hd O q i) (side q) = atWire (hd O q' j) (side q') at he
    rw [sameQ,sameQ] at he
    subst q'
    have hx := congrArg (fun t : Start O => t.val.1.val) eq
    change hd O q i = hd O q j at hx
    have e := (wire_struct O q).2 i j (hd O q i) (hd_mem O q i) (hx ▸ hd_mem O q j)
    cases e; rfl
  · rintro ⟨⟨x,b⟩,hs⟩
    obtain ⟨i,hi⟩ := (has_index O (atWire x.val b) x.val).1 hs
    refine ⟨⟨_,i⟩,Subtype.ext (Prod.ext (Subtype.ext hi) (side_at x.val b))⟩

private theorem coordinates {m n : ℕ} (S : FiducialFamily)
    (L : ∀ x : X m n, Ω × Ω → Label (Setting m n) (Outcome m n) x)
    (hL : IsFiducialLabels S L) (O : Finset (X m n)) :
    ∃ e : omegaC L O ≃ (∀ q : Q m n, Idx O q → Ω),
      ∀ k q i, onQubit q (famPairs L O k.val (hd O q i)) = e k q i := by
  classical
  obtain ⟨base,hb⟩ := clump_coordinate_equivalence S L hL O
  let b := Equiv.ofBijective (tag O) (tag_bijective O)
  let pull : (Start O → Ω) ≃ ((j : Σ q : Q m n, Idx O q) → Ω) :=
    (Equiv.arrowCongr b (Equiv.refl Ω)).symm
  let e := base.trans (pull.trans (Equiv.piCurry (β := Idx O) (fun _ _ => Ω)))
  refine ⟨e,?_⟩
  intro k q i
  change _ = base k (tag O ⟨q,i⟩)
  cases q <;> exact (hb k (tag O ⟨_,i⟩)).symm

private theorem tail_zero {m n : ℕ} (L : ∀ x : X m n, Ω × Ω → Label (Setting m n) (Outcome m n) x)
    (O : Finset (X m n)) (k : omegaC L O) (q : Q m n) (i : Idx O q)
    (x : X m n) (hx : x ∈ runAt O q i) (ne : x ≠ hd O q i) :
    onQubit q (famPairs L O k.val x) = 0 := by
  classical
  have no : ¬ IsClumpStart O q x := by
    intro hs
    obtain ⟨j,hj⟩ := (has_index O q x).1 hs
    have eq := (wire_struct O q).2 i j x hx (hj ▸ hd_mem O q j)
    exact ne (eq ▸ hj.symm)
  have flags := (Finset.mem_filter.mp k.property).2 x (inside O q i x hx)
  have hw := at_side _ _ ((wire_struct O q).1 i |>.2 x hx)
  cases q with
  | inl u =>
    change Sum.inl x.1 = (Sum.inl u : Q m n) at hw
    exact flags.1 (hw ▸ no)
  | inr v =>
    change Sum.inr x.2 = (Sum.inr v : Q m n) at hw
    exact flags.2 (hw ▸ no)

end ClumpRouting
open ClumpRouting
private theorem clump_word_routing {m n : ℕ} (S : FiducialFamily)
    (L : ∀ x : X m n, Ω × Ω → Label (Setting m n) (Outcome m n) x) (hL : IsFiducialLabels S L)
    (O : Finset (X m n)) (l : ∀ x : O, omegaOne L x.val) (outside : X m n → Ω × Ω) :
    let r := fun q => (clumps O q).length
    let run := fun q (i : Fin (r q)) => (clumps O q)[i.val]
    let digits := fun q (i : Fin (r q)) => (run q i).map (fun x => onQubit q (famPairs L O l x))
    let word := fun q (v : ∀ x : O, omegaOne L x.val) =>
      (qubitVertices q).map (fun x => onQubit q (if x ∈ O then famPairs L O v x else outside x))
    ∃ (initial : Q m n → List Ω) (gap : ∀ q, Fin (r q) → List Ω)
      (e : omegaC L O ≃ (∀ q, Fin (r q) → Ω)),
      (∀ q, word q l = initial q ++ (List.finRange (r q)).flatMap (fun i => digits q i ++ gap q i)) ∧
      (∀ k q, (word q k.val).filter (· != 0) =
        (initial q ++ (List.finRange (r q)).flatMap (fun i => [e k q i] ++ gap q i)).filter (· != 0)) ∧
      ∀ k q i, (run q i).head?.map (fun x => onQubit q (famPairs L O k.val x)) = some (e k q i) := by
  classical
  obtain ⟨e,head⟩ := coordinates S L hL O
  have parts (q : Q m n) := indexed (fun x : X m n => decide (x ∉ O)) (qubitVertices q)
  choose pre gap spec using parts
  let digit (q : Q m n) (x : X m n) := onQubit q (outside x)
  let read (q : Q m n) (v : ∀ x : O, omegaOne L x.val) (x : X m n) :=
    onQubit q (if x ∈ O then famPairs L O v x else outside x)
  refine ⟨fun q => (pre q).map (digit q), fun q i => (gap q i).map (digit q),e,?_,?_,?_⟩
  · intro q
    change (qubitVertices q).map (read q l) = _
    rw [(spec q).1,List.map_append,List.map_flatMap]
    congr 1
    · exact List.map_congr_left (fun x hx => by
        have ho : x ∉ O := of_decide_eq_true ((spec q).2.1 x hx)
        simp [read,digit,ho])
    · congr 1
      funext i
      rw [List.map_append]
      congr 1
      · exact List.map_congr_left (fun x hx => by simp [read,inside O q i x hx])
      · exact List.map_congr_left (fun x hx => by
          have ho : x ∉ O := of_decide_eq_true ((spec q).2.2 i x hx)
          simp [read,digit,ho])
  · intro k q
    have comp (i : Idx O q) :
        ((runAt O q i).map (read q k.val)).filter (· != 0) = [e k q i].filter (· != 0) := by
      obtain ⟨x,xs,hc⟩ := List.exists_cons_of_ne_nil (nonempty O q i)
      have hhead := hopt O q i
      rw [hc] at hhead
      have hdEq : x = hd O q i := Option.some.inj hhead
      have hh : read q k.val x = e k q i := by
        rw [hdEq]
        simpa [read,inside O q i _ (hd_mem O q i)] using head k q i
      have hn := ((wire_struct O q).1 i).1
      rw [hc,List.nodup_cons] at hn
      have tz : (xs.map (read q k.val)).filter (· != 0) = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro y hy
        obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hy
        have mem : z ∈ runAt O q i := hc ▸ List.mem_cons_of_mem x hz
        have ne : z ≠ hd O q i := fun e => hn.1 ((e.trans hdEq.symm) ▸ hz)
        simp [read,inside O q i _ mem,tail_zero L O k q i z mem ne]
      rw [hc,List.map_cons,hh]
      simp [List.filter_cons,tz]
    change ((qubitVertices q).map (read q k.val)).filter _ = _
    rw [(spec q).1,List.map_append,List.map_flatMap]
    simp only [List.filter_append,List.filter_flatMap]
    congr 1
    · apply congrArg (List.filter _)
      exact List.map_congr_left (fun x hx => by
        have ho : x ∉ O := of_decide_eq_true ((spec q).2.1 x hx)
        simp [read,digit,ho])
    · congr 1
      funext i
      simp only [List.map_append,List.filter_append]
      refine congrArg₂ List.append (comp i) (congrArg (List.filter _) ?_)
      exact List.map_congr_left (fun x hx => by
        have ho : x ∉ O := of_decide_eq_true ((spec q).2.2 i x hx)
        simp [read,digit,ho])
  · intro k q i
    change (runAt O q i).head?.map _ = _
    rw [hopt,Option.map_some,head]

open HardyCausaloid HardyFLocal
namespace ClumpAssembly
-- Wire-order lemmas from the accepted equal-clump-composites proof.
private theorem wire_vertex_filter {m n : ℕ} (q : Q m n) :
    (vertexList m n).filter (fun x => match q with
      | .inl u => decide (x.1 = u) | .inr v => decide (x.2 = v)) = qubitVertices q := by
  cases q with
  | inl u =>
    have aux (us : List (Fin m)) :
        (us.product (List.finRange n)).filter (fun x => decide (x.1 = u)) =
          (us.filter (fun i => decide (i = u))).flatMap (fun i => (List.finRange n).map fun j => (i,j)) := by
      induction us with
      | nil => rfl
      | cons i us ih => by_cases h : i = u <;> simp [List.product] at ih <;> simp [List.product,List.filter_append,List.filter_map,Function.comp_def,h,ih]
    simpa [vertexList,qubitVertices,List.filter_eq] using aux (List.finRange m)
  | inr v =>
    have aux (us : List (Fin m)) :
        (us.product (List.finRange n)).filter (fun x => decide (x.2 = v)) = us.map fun i => (i,v) := by
      induction us with
      | nil => rfl
      | cons i us ih => simp [List.product] at ih; simp [List.product,List.filter_append,List.filter_map,Function.comp_def,List.filter_eq,ih]
    exact aux _

private theorem active_fold {A B : Type} (V : List B) (p : B → Bool) (f : A → B → A) (a : A) :
    V.foldl (fun s x => if p x then f s x else s) a = (V.filter p).foldl f a := by
  induction V generalizing a with
  | nil => rfl
  | cons x xs ih => by_cases h : p x <;> simp [h,ih]

private theorem fold_only_wire {m n : ℕ} {A : Type} (q : Q m n) (F G : A → X m n → A) (a : A) :
    (vertexList m n).foldl (fun b x => if q = .inl x.1 then F b x else if q = .inr x.2 then G b x else b) a =
      (qubitVertices q).foldl (match q with | .inl _ => F | .inr _ => G) a := by
  cases q with
  | inl i =>
    simpa [eq_comm] using (active_fold (vertexList m n) (fun z => decide (z.1 = i)) F a).trans
      (congrArg (fun l => l.foldl F a) (wire_vertex_filter (m := m) (n := n) (.inl i)))
  | inr j =>
    simpa [eq_comm] using (active_fold (vertexList m n) (fun z => decide (z.2 = j)) G a).trans
      (congrArg (fun l => l.foldl G a) (wire_vertex_filter (m := m) (n := n) (.inr j)))
private theorem comp_fold (S : FiducialFamily) (xs : List Ω) (a : Matrix (Fin 2) (Fin 2) ℂ) :
    compose S xs a = xs.foldl (fun b i => S.map i b) a := by
  induction xs generalizing a with
  | nil => rfl
  | cons x xs ih => exact ih _
private theorem comp_filter (S : FiducialFamily) (xs : List Ω) :
    compose S (xs.filter (· != 0)) = compose S xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    by_cases hx : x = 0
    · subst x; simp [compose,ih,S.map_zero]
    · simp [hx,compose,ih]
private theorem blocked {I : Type} (S : FiducialFamily) (is : List I) (p : List Ω)
    (f g : I → List Ω) (a : Matrix (Fin 2) (Fin 2) ℂ) :
    compose S (p ++ is.flatMap (fun i => f i ++ g i)) a =
      is.foldl (fun b i => compose S (g i) (compose S (f i) b)) (compose S p a) := by
  simp only [comp_fold,List.foldl_append]
  generalize (p.foldl _ a) = b
  induction is generalizing b with
  | nil => rfl
  | cons i is ih => simp only [List.flatMap_cons,List.foldl_append,List.foldl_cons,ih]
private theorem chain_word {V : Type} (S : FiducialFamily) (c : List V) (a : V → Ω) :
    chain (fun _ _ : V => pairTable S) (c.map (fun x => (x,a x))) =
      chainConst (pairTable S) (c.map a) := by
  induction c with
  | nil => rfl
  | cons x c ih =>
    cases c with
    | nil => rfl
    | cons y ys =>
      funext k
      simp only [List.map_cons,chainConst,chain] at ih ⊢
      exact Finset.sum_congr rfl (fun j _ => congrArg (· * _) (congrFun ih j))

private theorem weight {m n : ℕ} (S : FiducialFamily) (L : ∀ x : X m n, Ω × Ω → Label (Setting m n) (Outcome m n) x)
    (O : Finset (X m n)) (l : ∀ x : O, omegaOne L x.val) (k : omegaC L O)
    (v : ∀ q, Fin (clumps O q).length → Ω)
    (hv : ∀ q (i : Fin (clumps O q).length), ((clumps O q)[i.val]).head?.map
      (fun x => onQubit q (famPairs L O k.val x)) = some (v q i)) :
    (actualCausaloid S L).Λ O l k = ∏ q, ∏ i : Fin (clumps O q).length,
      chainConst (pairTable S) (((clumps O q)[i.val]).map (fun x => onQubit q (famPairs L O l x))) (v q i) := by
  classical
  change (∏ q : Q m n, ((clumps O q).map (fun c => clumpFactor (fun _ _ => pairTable S) q c (famPairs L O l) (famPairs L O k.val))).prod) = _
  apply Finset.prod_congr rfl
  intro q _
  have pp {T : Type} (xs : List T) (f : T → ℝ) : (xs.map f).prod = ∏ i : Fin xs.length, f xs[i.val] := by
    rw [← List.prod_ofFn, List.ofFn_getElem_eq_map]
  rw [pp]
  apply Finset.prod_congr rfl
  intro i _
  have hi := hv q i
  generalize he : (clumps O q)[i.val] = c at hi ⊢
  cases c with
  | nil => simp at hi
  | cons x xs =>
    simp only [List.head?_cons,Option.map_some,Option.some.injEq] at hi
    change chain (fun _ _ => pairTable S) ((x::xs).map _) _ = _
    rw [chain_word,hi]

private theorem wire_value {m n : ℕ} (S : FiducialFamily) (ρ : GlobalMat m n)
    (t : ∀ x, Label (Setting m n) (Outcome m n) x) (v : X m n → Ω × Ω)
    (h : ∀ x, labelOp (t x) = prodOp (S.map (v x).1) (S.map (v x).2)) :
    latticeProb ρ t = (∑ c, ∑ d, ρ c d * ∏ q : Q m n,
      (compose S ((qubitVertices q).map (fun x => onQubit q (v x)))
        (Matrix.single (c q) (d q) (1 : ℂ))).trace).re := by
  classical
  rw [product_lattice_trace ρ t _ _ h]
  congr 1
  apply Finset.sum_congr rfl; intro c _
  apply Finset.sum_congr rfl; intro d _
  congr 1
  apply Finset.prod_congr rfl; intro q _
  congr 1
  rw [comp_fold,List.foldl_map]
  let start := Matrix.single (c q) (d q) (1 : ℂ)
  have hf := fold_only_wire q (fun b x => S.map (v x).1 b) (fun b x => S.map (v x).2 b) start
  have lift (p : Prop) [Decidable p] (f g : Op (Fin 2)) (b : Matrix (Fin 2) (Fin 2) ℂ) :
      (if p then f else g) b = if p then f b else g b := by split <;> rfl
  cases q <;> simpa [start,onQubit,lift] using hf

private theorem label_decode {m n : ℕ} (S : FiducialFamily) (L : ∀ x : X m n, Ω × Ω → Label (Setting m n) (Outcome m n) x)
    (hL : IsFiducialLabels S L) (x : X m n) (z : omegaOne L x) :
    labelOp z.val = prodOp (S.map (decode L x z.val).1) (S.map (decode L x z.val).2) := by
  classical
  have hh := z.property
  obtain ⟨p,_,hp⟩ := Finset.mem_image.mp hh
  exact (congrArg labelOp (Function.invFun_eq ⟨p,hp⟩)).symm.trans (hL x _)

private theorem eval_fid {m n : ℕ} (S : FiducialFamily) (ρ : GlobalMat m n)
    (M : Model (Setting m n) (Outcome m n)) (hM : IsLatticeModel ρ M)
    (L : ∀ x : X m n, Ω × Ω → Label (Setting m n) (Outcome m n) x) (hL : IsFiducialLabels S L)
    (O : Finset (X m n)) (l : ∀ x : O, omegaOne L x.val)
    (s : ∀ x, Label (Setting m n) (Outcome m n) x) (hs : ∀ x, x ∉ O → s x ∈ omegaOne L x) :
    regionTable M O (fun x => (l x).val) s =
      (∑ c, ∑ d, ρ c d * ∏ q : Q m n,
        (compose S ((qubitVertices q).map (fun x => onQubit q (if x ∈ O then famPairs L O l x else decode L x (s x))))
          (Matrix.single (c q) (d q) (1 : ℂ))).trace).re := by
  classical
  let t := glue O (fun x => (l x).val) s
  change M.prob (fun x => (t x).1) (fun x => (t x).2) = _
  rw [hM]
  apply wire_value
  intro x
  by_cases hx : x ∈ O
  · simpa [t,glue,hx,famPairs] using label_decode S L hL x (l ⟨x,hx⟩)
  · simpa [t,glue,hx] using label_decode S L hL x ⟨s x,hs x hx⟩

end ClumpAssembly

open ClumpAssembly
theorem solution {m n : ℕ} (ρ : GlobalMat m n) (_hρ : IsDensity ρ)
    (M : Model (Setting m n) (Outcome m n)) (hM : IsLatticeModel ρ M) (S : FiducialFamily)
    (L : ∀ x : X m n, Ω × Ω → Label (Setting m n) (Outcome m n) x) (hL : IsFiducialLabels S L)
    (O : Finset (X m n)) (α : Lab (Setting m n) (Outcome m n) O)
    (s : ∀ x, Label (Setting m n) (Outcome m n) x) :
    regionTable M O α s = (actualCausaloid S L).r O α ⬝ᵥ (actualCausaloid S L).state M O s := by
  classical
  refine clumping_from_product_experiments ρ M hM S L hL O ?_ α s
  intro l t ht
  let r (q : Q m n) := (clumps O q).length
  let digits (q : Q m n) (i : Fin (r q)) :=
    ((clumps O q)[i.val]).map fun x => onQubit q (famPairs L O l x)
  let word (q : Q m n) (v : ∀ x : O, omegaOne L x.val) :=
    (qubitVertices q).map fun x => onQubit q (if x ∈ O then famPairs L O v x else decode L x (t x))
  obtain ⟨pre,gap,e,raw,packed,head⟩ := clump_word_routing S L hL O l (fun x => decode L x (t x))
  let C := actualCausaloid S L
  let entry (v : ∀ x : O, omegaOne L x.val) (c d : Q m n → Fin 2) :=
    ∏ q : Q m n, (compose S (word q v) (Matrix.single (c q) (d q) (1:ℂ))).trace
  have expand (c d : Q m n → Fin 2) :
      entry l c d = ∑ k : omegaC L O, C.Λ O l k • entry k.val c d := by
    let a := fun q => compose S (pre q) (Matrix.single (c q) (d q) (1:ℂ))
    let g := fun q (i : Fin (r q)) => compose S (gap q i)
    let tr := fun q (f : Fin (r q) → Op (Fin 2)) =>
      ((List.finRange (r q)).foldl (fun b i => g q i (f i b)) (a q)).trace
    have orig : entry l c d = ∏ q, tr q (fun i => compose S (digits q i)) := by
      apply Finset.prod_congr rfl
      intro q _
      rw [show word q l = _ from raw q,blocked]
    have compressed (k : omegaC L O) : entry k.val c d = ∏ q, tr q (fun i => S.map (e k q i)) := by
      apply Finset.prod_congr rfl
      intro q _
      rw [← comp_filter S (word q k.val),packed k q,comp_filter,blocked]
      simp [tr,g,a,compose,r]
    rw [orig,separated_wire_clump_expansion r S a g digits,← e.sum_comp]
    apply Finset.sum_congr rfl
    intro k _
    rw [compressed,weight S L O l k (e k) (head k)]
  have prob (v : ∀ x : O, omegaOne L x.val) :
      regionTable M O (fun x => (v x).val) t = (∑ c, ∑ d, ρ c d * entry v c d).re :=
    eval_fid S ρ M hM L hL O v t ht
  rw [prob l]
  change _ = ∑ k : omegaC L O, C.Λ O l k * regionTable M O (fun x => (k.val x).val) t
  simp_rw [prob]
  have term (c d : Q m n → Fin 2) :
      ρ c d * entry l c d = ∑ k : omegaC L O, C.Λ O l k • (ρ c d * entry k.val c d) := by
    rw [expand,Finset.mul_sum]
    apply Finset.sum_congr rfl; intro k _; rw [mul_smul_comm]
  simp_rw [term,Complex.re_sum,Complex.smul_re,smul_eq_mul]
  simp only [Finset.mul_sum]
  exact (Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)).trans Finset.sum_comm
