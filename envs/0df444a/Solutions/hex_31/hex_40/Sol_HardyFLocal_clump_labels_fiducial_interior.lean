-- Prove2me | solution 1 for HardyFLocal.clump_labels_fiducial_interior
-- status  : ACCEPTED   (prove)
-- author  : @Brian Carpenter
-- created : 2026-12-15T02:05:55.724405+00:00
-- url     : https://prove2.me/submissions/1ef7a676-019b-4395-b337-9aefa50b0e6b

import Definitions.hex_0e.hex_fb.Def_HardyFLocal_ClumpCausaloid
import Theorems.hex_98.hex_1f.Thm_HardyFLocal_four_projector_process_tomography
import Theorems.hex_d3.hex_21.Thm_HardyFLocal_crossed_wire_instrument
import Theorems.hex_93.hex_a2.Thm_HardyFLocal_product_lattice_trace
import Theorems.hex_33.hex_58.Thm_HardyFLocal_clumping_computes_probabilities
import Theorems.hex_33.hex_34.Thm_HardyFLocal_clump_fiducial_from_test_table
open HardyFLocal HardyCausaloid
open scoped Matrix Kronecker ComplexOrder
namespace InteriorTests
private abbrev Mat := Matrix (Fin 2) (Fin 2) ℂ
private def sites {V : Type} (bs : List (List V × V)) : List V :=
  bs.flatMap (fun z => z.1 ++ [z.2])

private theorem segments {V : Type} (p : V → Bool) (xs : List V)
    (last : ∀ x, xs.getLast? = some x → p x = true) :
    ∃ bs : List (List V × V), xs = sites bs ∧
      xs.splitOnP p = bs.map Prod.fst ++ [[]] ∧
      ∀ z ∈ bs, p z.2 = true ∧ ∀ y ∈ z.1, p y = false := by
  induction xs with
  | nil => exact ⟨[],rfl,rfl,by simp⟩
  | cons x xs ih =>
    have lt : ∀ y, xs.getLast? = some y → p y = true := by
      intro y hy
      cases xs with
      | nil => simp at hy
      | cons z zs => exact last y (by simpa using hy)
    obtain ⟨bs,flat,cut,ok⟩ := ih lt
    by_cases hx : p x = true
    · refine ⟨([],x)::bs,?_,?_,?_⟩
      · simp [sites] at flat ⊢; exact flat
      · simp [List.splitOnP_cons_eq_if_modifyHead,hx,cut]
      · intro z hz; rcases List.mem_cons.mp hz with rfl|h
        · exact ⟨hx,by simp⟩
        · exact ok _ h
    · cases bs with
      | nil =>
        have e : xs = [] := flat
        subst xs
        exact False.elim (hx (last x rfl))
      | cons z zs =>
        obtain ⟨c,g⟩ := z
        refine ⟨(x::c,g)::zs,?_,?_,?_⟩
        · simpa [sites] using congrArg (x :: ·) flat
        · simp [List.splitOnP_cons_eq_if_modifyHead,hx,cut]
        · intro z hz; rcases List.mem_cons.mp hz with rfl|h
          · have good := ok _ List.mem_cons_self
            exact ⟨good.1,by simpa using And.intro (Bool.eq_false_iff.mpr hx) good.2⟩
          · exact ok _ (List.mem_cons_of_mem _ h)

private def effect (P : Fin 4 → Mat) : Option (Fin 4) → Mat
  | none => 1
  | some i => P i
private def input {V : Type} (t : V → Fin 4 × Fin 4) : List V → Fin 4
  | [] => 0
  | x::_ => (t x).1
private def output {V : Type} (t : V → Fin 4 × Fin 4) : List V → Option (Fin 4)
  | [] => none
  | x::_ => some (t x).2
private noncomputable def step {V : Type} (p : V → Bool) (P : Fin 4 → Mat)
    (ctrl : V → Option (Fin 4) × Fin 4) (U : V → Op (Fin 2)) (A : Mat) (x : V) : Mat :=
  if p x then (effect P (ctrl x).1 * A).trace • P (ctrl x).2 else U x A
private noncomputable def response {V : Type} (P : Fin 4 → Mat) (t : V → Fin 4 × Fin 4)
    (U : V → Op (Fin 2)) (c : List V) : ℂ :=
  (effect P (output t c) * c.foldl (fun A x => U x A) (P (input t c))).trace

private theorem fold_eq {V A : Type} (xs : List V) (f g : A → V → A)
    (eq : ∀ x ∈ xs, ∀ a, f a x = g a x) (a : A) : xs.foldl f a = xs.foldl g a := by
  induction xs generalizing a with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.foldl_cons,eq x List.mem_cons_self]
    exact ih (fun y hy => eq y (List.mem_cons_of_mem _ hy)) _
private theorem fold_scalar {V : Type} (c : List V) (U : V → Op (Fin 2)) (s : ℂ) (a : Mat) :
    c.foldl (fun A x => U x A) (s • a) = s • c.foldl (fun A x => U x A) a := by
  induction c generalizing a with
  | nil => rfl
  | cons x xs ih => simp only [List.foldl_cons,map_smul,ih]

private theorem controls {V : Type} (p : V → Bool) (P : Fin 4 → Mat) (hP : ∀ i, (P i).trace = 1)
    (t : V → Fin 4 × Fin 4) (bs : List (List V × V)) (g : V) (hg : p g = true)
    (legal : ∀ z ∈ bs, p z.2 = true ∧ ∀ y ∈ z.1, p y = false)
    (nd : (g :: sites bs).Nodup) (e : Option (Fin 4)) :
    ∃ ctrl : V → Option (Fin 4) × Fin 4, ∀ (U : V → Op (Fin 2)) (A : Mat),
      ((g :: sites bs).foldl (step p P ctrl U) A).trace =
        (effect P e * A).trace * (bs.map (fun z => response P t U z.1)).prod := by
  classical
  induction bs generalizing g e with
  | nil =>
    refine ⟨fun _ => (e,0),?_⟩
    intro U A; simp [sites,step,hg,hP]
  | cons z bs ih =>
    obtain ⟨c,j⟩ := z
    have spec := legal (c,j) List.mem_cons_self
    change (g :: ((c ++ [j]) ++ sites bs)).Nodup at nd
    have notmem : g ∉ j :: sites bs := by
      intro h; apply (List.nodup_cons.mp nd).1
      simpa [List.append_assoc] using List.mem_append_right c h
    have nd' : (j :: sites bs).Nodup := by
      have h := (List.nodup_cons.mp nd).2
      rw [List.append_assoc] at h
      exact (List.nodup_append.mp h).2.1
    obtain ⟨f,hf⟩ := ih j spec.1 (fun z hz => legal z (List.mem_cons_of_mem _ hz)) nd' (output t c)
    let ctrl := Function.update f g (e,input t c)
    refine ⟨ctrl,?_⟩
    intro U A
    let z := (effect P e * A).trace
    have atg : step p P ctrl U A g = z • P (input t c) := by simp [step,ctrl,hg,z]
    have inrun : c.foldl (step p P ctrl U) (z • P (input t c)) =
        z • c.foldl (fun B x => U x B) (P (input t c)) :=
      (fold_eq _ _ _ (fun x hx B => by simp [step,spec.2 x hx]) _).trans (fold_scalar _ _ _ _)
    have rest (B : Mat) : (j :: sites bs).foldl (step p P ctrl U) B =
        (j :: sites bs).foldl (step p P f U) B := by
      apply fold_eq
      intro x hx b
      have ne : x ≠ g := fun eq => notmem (eq ▸ hx)
      simp [step,ctrl,ne]
    have ls : sites ((c,j)::bs) = c ++ (j::sites bs) := by simp [sites,List.append_assoc]
    rw [ls]
    rw [List.foldl_cons,atg,List.foldl_append,inrun,rest,hf]
    simp [response,Matrix.trace_smul,z,mul_assoc]

private theorem omit_empty {V : Type} (cs : List (List V)) (f : List V → ℂ) (h : f [] = 1) :
    ((cs.filter (fun c => !c.isEmpty)).map f).prod = (cs.map f).prod := by
  induction cs with
  | nil => rfl
  | cons c cs ih => cases c <;> simp [h,ih]
private theorem wire_controls {V : Type} (p : V → Bool) (xs : List V) (nd : xs.Nodup)
    (first : ∀ x, xs.head? = some x → p x = true) (last : ∀ x, xs.getLast? = some x → p x = true)
    (P : Fin 4 → Mat) (hP : ∀ i, (P i).trace = 1) (t : V → Fin 4 × Fin 4) :
    ∃ ctrl : V → Option (Fin 4) × Fin 4, ∀ (U : V → Op (Fin 2)) (A : Mat),
      (xs.foldl (step p P ctrl U) A).trace = A.trace *
        ((((xs.splitOnP p).filter (fun c => !c.isEmpty)).map (response P t U)).prod) := by
  classical
  cases xs with
  | nil => exact ⟨fun _ => (none,0),fun _ _ => by simp⟩
  | cons g ys =>
    have hg := first g rfl
    have last' (y : V) (h : ys.getLast? = some y) : p y = true := by
      cases ys with
      | nil => simp at h
      | cons z zs => exact last y (by simpa using h)
    obtain ⟨bs,flat,cut,legal⟩ := segments p ys last'
    obtain ⟨ctrl,hc⟩ := controls p P hP t bs g hg legal (flat ▸ nd) none
    refine ⟨ctrl,fun U A => ?_⟩
    have hnil : response P t U [] = 1 := by simp [response,effect,input,output,hP]
    rw [omit_empty _ _ hnil,List.splitOnP_cons_eq_if_modifyHead,if_pos hg,cut]
    simpa [flat,effect,hnil,List.map_map,Function.comp_def] using hc U A

private theorem interior_ends {m n : ℕ} (O : Finset (X m n)) (ho : Interior O) (q : Q m n) :
    (∀ x, (qubitVertices q).head? = some x → x ∉ O) ∧
    (∀ x, (qubitVertices q).getLast? = some x → x ∉ O) := by
  cases q with
  | inl u =>
    cases n with
    | zero => simp [qubitVertices,List.finRange_zero]
    | succ n =>
      constructor
      · intro x h hx
        simp [qubitVertices,List.finRange_succ] at h
        have := (ho _ (h ▸ hx)).2.2.1
        simp at this
      · intro x h hx
        simp [qubitVertices,List.finRange_succ_last] at h
        have := (ho _ (h ▸ hx)).2.2.2
        simp at this
  | inr v =>
    cases m with
    | zero => simp [qubitVertices,List.finRange_zero]
    | succ m =>
      constructor
      · intro x h hx
        simp [qubitVertices,List.finRange_succ] at h
        have := (ho _ (h ▸ hx)).1
        simp at this
      · intro x h hx
        simp [qubitVertices,List.finRange_succ_last] at h
        have := (ho _ (h ▸ hx)).2.1
        simp at this

-- Ordered clump heads and wire filtering, from the accepted regional probability proof.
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
private theorem label_decode {m n : ℕ} (S : FiducialFamily) (L : ∀ x : X m n, Ω × Ω → Label (Setting m n) (Outcome m n) x)
    (hL : IsFiducialLabels S L) (x : X m n) (z : omegaOne L x) :
    labelOp z.val = prodOp (S.map (decode L x z.val).1) (S.map (decode L x z.val).2) := by
  classical
  have hh := z.property
  obtain ⟨p,_,hp⟩ := Finset.mem_image.mp hh
  exact (congrArg labelOp (Function.invFun_eq ⟨p,hp⟩)).symm.trans (hL x _)


-- Four-projector tests from the accepted two-qubit expansion proof.
private theorem cp_hp {ι : Type} [Fintype ι] (Φ : Op ι) (h : IsCP Φ) :
    Φ ∈ hpMaps ι := by
  obtain ⟨r,K,hK⟩ := h
  intro A hA
  rw [hK]
  change (∑ i, K i * A * (K i)ᴴ)ᴴ = _
  simp only [Matrix.conjTranspose_sum, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    hA.eq, mul_assoc]

private noncomputable def traceTest {ι : Type} [Fintype ι] (A B : Matrix ι ι ℂ) :
    Op ι →ₗ[ℂ] ℂ where
  toFun Φ := (B * Φ A).trace
  map_add' Φ Ψ := by simp [mul_add]
  map_smul' r Φ := by simp [Matrix.mul_smul]

private theorem traceTest_real {ι : Type} [Fintype ι] {A B : Matrix ι ι ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) :
    (((A * B).trace.re : ℝ) : ℂ) = (A * B).trace := by
  apply Complex.conj_eq_iff_re.mp
  change star (A * B).trace = (A * B).trace
  rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hA.eq, hB.eq, Matrix.trace_mul_comm]


private theorem test_columns_independent (S : FiducialFamily)
    (P : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ)
    (hsep : ∀ Φ ∈ hpMaps (Fin 2), ∀ Ψ ∈ hpMaps (Fin 2),
      (∀ i j, (P j * Φ (P i)).trace.re = (P j * Ψ (P i)).trace.re) ↔ Φ = Ψ) :
    LinearIndependent ℝ (fun k : Ω => fun t : Fin 4 × Fin 4 =>
      (traceTest (P t.1) (P t.2) (S.map k)).re) := by
  classical
  apply Fintype.linearIndependent_iff.mpr
  intro c hc
  apply Fintype.linearIndependent_iff.mp S.linearIndependent
  apply (hsep _ ((hpMaps _).sum_mem fun k _ =>
    (hpMaps _).smul_mem (c k) (cp_hp _ (S.cp k))) 0 (hpMaps _).zero_mem).mp
  intro i j
  have h := congrFun hc (i,j)
  change (traceTest (P i) (P j) (∑ k, c k • S.map k)).re = _
  simpa [LinearMap.map_smul_of_tower, traceTest] using h



private abbrev Test := Fin 4 × Fin 4
private noncomputable def score (P : Fin 4 → Mat) (S : FiducialFamily) (l : Ω) (t : Test) : ℝ :=
  (P t.2 * S.map l (P t.1)).trace.re
private noncomputable def coord {m n : ℕ} (O : Finset (X m n))
    (L : ∀ x : X m n, Ω × Ω → Label (Setting m n) (Outcome m n) x)
    (k : omegaC L O) (i : Start O) :=
  if i.val.2 then (famPairs L O k.val i.val.1.val).1 else (famPairs L O k.val i.val.1.val).2

private theorem response_head {m n : ℕ} (P : Fin 4 → Mat) (hP : ∀ i, (P i).IsHermitian)
    (S : FiducialFamily) (L : ∀ x : X m n, Ω × Ω → Label (Setting m n) (Outcome m n) x)
    (O : Finset (X m n)) (k : omegaC L O) (q : Q m n) (i : Idx O q) (t : X m n → Test) :
    response P t (fun x => S.map (onQubit q (famPairs L O k.val x))) (runAt O q i) =
      (score P S (coord O L k (tag O ⟨q,i⟩)) (t (hd O q i)) : ℂ) := by
  obtain ⟨x,xs,hc⟩ := List.exists_cons_of_ne_nil (nonempty O q i)
  have same := hopt O q i
  rw [hc] at same
  have hx : x = hd O q i := Option.some.inj same
  let label := fun y => onQubit q (famPairs L O k.val y)
  have hcoord : label x = coord O L k (tag O ⟨q,i⟩) := by rw [hx]; cases q <;> rfl
  have tail (y) (hy : y ∈ xs) : label y = 0 := by
    have nd := ((wire_struct O q).1 i).1
    rw [hc,List.nodup_cons] at nd
    exact tail_zero L O k q i y (hc ▸ List.mem_cons_of_mem x hy) (fun e => nd.1 ((e.trans hx.symm) ▸ hy))
  have skip (a : Mat) : xs.foldl (fun b y => S.map (label y) b) a = a := by
    have eq := fold_eq xs (fun b y => S.map (label y) b) (fun b _ => b)
      (fun y hy b => by simp [tail y hy,S.map_zero]) a
    simpa using eq
  rw [hc,← hx,← hcoord]
  change (P (t x).2 * xs.foldl (fun b y => S.map (label y) b) (S.map (label x) (P (t x).1))).trace = _
  rw [skip]
  exact (traceTest_real (hP _) (cp_hp _ (S.cp _) _ (hP _))).symm

private theorem wire_program {m n : ℕ} (P : Fin 4 → Mat) (hP : ∀ i, (P i).IsHermitian)
    (unit : ∀ i, (P i).trace = 1) (S : FiducialFamily)
    (L : ∀ x : X m n, Ω × Ω → Label (Setting m n) (Outcome m n) x)
    (O : Finset (X m n)) (ho : Interior O) (t : Start O → Test) :
    ∃ ctrl : Q m n → X m n → Option (Fin 4) × Fin 4, ∀ (q : Q m n) (k : omegaC L O) (A : Mat),
      ((qubitVertices q).foldl (step (fun x => decide (x ∉ O)) P (ctrl q)
        (fun x => S.map (onQubit q (famPairs L O k.val x)))) A).trace = A.trace *
        ∏ i : Idx O q, (score P S (coord O L k (tag O ⟨q,i⟩)) (t (tag O ⟨q,i⟩)) : ℂ) := by
  classical
  let tests (q : Q m n) (x : X m n) : Test :=
    if h : ∃ i : Idx O q, hd O q i = x then t (tag O ⟨q,h.choose⟩) else (0,0)
  have athead (q : Q m n) (i : Idx O q) : tests q (hd O q i) = t (tag O ⟨q,i⟩) := by
    have h : ∃ j : Idx O q, hd O q j = hd O q i := ⟨i,rfl⟩
    dsimp only [tests]
    rw [dif_pos h]
    have e := (wire_struct O q).2 h.choose i _ ((congrArg (fun x => x ∈ runAt O q h.choose) h.choose_spec).mp (hd_mem O q h.choose)) (hd_mem O q i)
    rw [e]
  have run (q : Q m n) := wire_controls (fun x => decide (x ∉ O)) (qubitVertices q) (wireDistinct q)
    (fun x hx => decide_eq_true ((interior_ends O ho q).1 x hx))
    (fun x hx => decide_eq_true ((interior_ends O ho q).2 x hx)) P unit (tests q)
  choose ctrl hc using run
  refine ⟨ctrl,?_⟩
  intro q k A
  rw [hc]
  congr 1
  change ((clumps O q).map _).prod = _
  have pp {T : Type} (xs : List T) (f : T → ℂ) : (xs.map f).prod = ∏ i : Fin xs.length, f xs[i.val] := by
    rw [← List.prod_ofFn,List.ofFn_getElem_eq_map]
  rw [pp]
  apply Finset.prod_congr rfl
  intro i _
  exact (response_head P hP S L O k q i (tests q)).trans (by rw [athead])

private theorem unit_trace_prod {m n : ℕ} (c d : Q m n → Fin 2) :
    (∏ q, (Matrix.single (c q) (d q) (1 : ℂ)).trace) = if c = d then 1 else 0 := by
  classical
  by_cases eq : c = d
  · subst d; simp [Matrix.trace_single_eq_same]
  · obtain ⟨q,ne⟩ := Function.ne_iff.mp eq
    rw [if_neg eq]
    exact Finset.prod_eq_zero (Finset.mem_univ q) (Matrix.trace_single_eq_of_ne _ _ _ ne)

private theorem product_readout {m n : ℕ} (ρ : GlobalMat m n) (t : ∀ x, Label (Setting m n) (Outcome m n) x)
    (U : Q m n → X m n → Op (Fin 2))
    (h : ∀ x, labelOp (t x) = prodOp (U (.inl x.1) x) (U (.inr x.2) x)) :
    latticeProb ρ t = (∑ c, ∑ d, ρ c d * ∏ q : Q m n,
      ((qubitVertices q).foldl (fun B x => U q x B) (Matrix.single (c q) (d q) (1:ℂ))).trace).re := by
  classical
  rw [product_lattice_trace ρ t _ _ h]
  congr 1
  apply Finset.sum_congr rfl; intro c _
  apply Finset.sum_congr rfl; intro d _
  congr 1
  apply Finset.prod_congr rfl; intro q _
  congr 1
  let start := Matrix.single (c q) (d q) (1 : ℂ)
  have wire (S : Q m n → X m n → Op (Fin 2)) :
      (vertexList m n).foldl (fun b x => (if q = .inl x.1 then S (.inl x.1) x else
        if q = .inr x.2 then S (.inr x.2) x else LinearMap.id) b) start =
          (qubitVertices q).foldl (fun b x => S q x b) start := by
    have same (b : Matrix (Fin 2) (Fin 2) ℂ) (x : X m n) :
        (if q = .inl x.1 then S (.inl x.1) x else if q = .inr x.2 then S (.inr x.2) x else LinearMap.id) b =
          if q = .inl x.1 then S q x b else if q = .inr x.2 then S q x b else b := by
      by_cases h₁ : q = .inl x.1
      · rw [if_pos h₁,if_pos h₁,h₁]
      · rw [if_neg h₁,if_neg h₁]
        by_cases h₂ : q = .inr x.2
        · rw [if_pos h₂,if_pos h₂,h₂]
        · rw [if_neg h₂,if_neg h₂]; rfl
    simp_rw [same]
    have hh := fold_only_wire q (fun b x => S q x b) (fun b x => S q x b) start
    cases q <;> exact hh
  exact wire U

open Classical in
private theorem realize {m n : ℕ} (ρ : GlobalMat m n) (hρ : IsDensity ρ)
    (M : Model (Setting m n) (Outcome m n)) (hM : IsLatticeModel ρ M) (S : FiducialFamily)
    (L : ∀ x : X m n, Ω × Ω → Label (Setting m n) (Outcome m n) x) (hL : IsFiducialLabels S L)
    (O : Finset (X m n)) (ho : Interior O) (P : Fin 4 → Mat) (herm : ∀ i, (P i).IsHermitian)
    (unit : ∀ i, (P i).trace = 1) (idem : ∀ i, P i * P i = P i) (t : Start O → Test) :
    ∃ s : ∀ x, Label (Setting m n) (Outcome m n) x, ∀ k : omegaC L O,
      (actualCausaloid S L).state M O s k = ∏ i : Start O, score P S (coord O L k i) (t i) := by
  classical
  obtain ⟨ctrl,hctrl⟩ := wire_program P herm unit S L O ho t
  let E (q : Q m n) (x : X m n) := effect P (ctrl q x).1
  let R (q : Q m n) (x : X m n) := P (ctrl q x).2
  have eh (q : Q m n) (x : X m n) : (E q x).IsHermitian := by
    dsimp [E]
    cases (ctrl q x).1 with
    | none => exact Matrix.isHermitian_one
    | some i => exact herm i
  have ei (q : Q m n) (x : X m n) : E q x * E q x = E q x := by
    dsimp [E]
    cases (ctrl q x).1 with
    | none => exact one_mul _
    | some i => exact idem i
  have crossing (x : X m n) := crossed_wire_instrument (E (.inl x.1) x) (E (.inr x.2) x)
    (R (.inl x.1) x) (R (.inr x.2) x) (eh _ _) (eh _ _) (herm _) (herm _) (ei _ _) (ei _ _)
    (idem _) (idem _) (unit _) (unit _)
  choose I F G prod right left using crossing
  let s : ∀ x, Label (Setting m n) (Outcome m n) x := fun x => ⟨I x,0⟩
  refine ⟨s,?_⟩
  intro k
  let ops (q : Q m n) (x : X m n) := S.map (onQubit q (famPairs L O k.val x))
  let U (q : Q m n) (x : X m n) := if x ∈ O then ops q x else if side q then F x else G x
  let total := glue O (fun x => (k.val x).val) s
  have acts (x : X m n) : labelOp (total x) = prodOp (U (.inl x.1) x) (U (.inr x.2) x) := by
    by_cases hx : x ∈ O
    · simpa [total,glue,U,ops,onQubit,famPairs,hx] using label_decode S L hL x (k.val ⟨x,hx⟩)
    · have out : total x = s x := dif_neg hx
      rw [out]
      simpa [s,U,side,labelOp,hx] using prod x
  have agrees (q : Q m n) (x : X m n) (hx : x ∈ qubitVertices q) (B : Mat) :
      U q x B = step (fun z => decide (z ∉ O)) P (ctrl q) (ops q) B x := by
    by_cases h : x ∈ O
    · simp [U,step,h]
    · cases q with
      | inl u =>
        obtain ⟨v,_,rfl⟩ := List.mem_map.mp hx
        simpa [U,step,h,side,E,R] using right (u,v) B
      | inr v =>
        obtain ⟨u,_,rfl⟩ := List.mem_map.mp hx
        simpa [U,step,h,side,E,R] using left (u,v) B
  let w (i : Start O) := score P S (coord O L k i) (t i)
  have changeIndices :
      (∏ q : Q m n, ∏ i : Idx O q, (w (tag O ⟨q,i⟩) : ℂ)) = ((∏ i : Start O, w i : ℝ) : ℂ) := by
    rw [Complex.ofReal_prod,← Fintype.prod_sigma']
    exact (Equiv.ofBijective (tag O) (tag_bijective O)).prod_comp (fun i => (w i : ℂ))
  have eval (c d : Q m n → Fin 2) :
      (∏ q : Q m n, ((qubitVertices q).foldl (fun B x => U q x B)
        (Matrix.single (c q) (d q) (1:ℂ))).trace) =
      (if c = d then 1 else 0) * ((∏ i, w i : ℝ) : ℂ) := by
    rw [← unit_trace_prod,← changeIndices,← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro q _
    rw [fold_eq _ _ _ (agrees q)]
    exact hctrl q k _
  change M.prob (fun x => (total x).1) (fun x => (total x).2) = _
  rw [hM]
  change latticeProb ρ total = ∏ i, w i
  rw [product_readout ρ total U acts]
  simp only [eval,← mul_assoc,← Finset.sum_mul]
  have diagonal (c : Q m n → Fin 2) : (∑ d, ρ c d * (if c = d then 1 else 0)) = ρ c c := by
    simp [mul_ite]
  simp only [diagonal]
  change (ρ.trace * ((∏ i, w i : ℝ) : ℂ)).re = _
  rw [hρ.2,one_mul,Complex.ofReal_re]
end InteriorTests
open InteriorTests
theorem solution {m n : ℕ} (ρ : GlobalMat m n) (hρ : IsDensity ρ)
    (M : Model (Setting m n) (Outcome m n)) (hM : IsLatticeModel ρ M) (S : FiducialFamily)
    (L : ∀ x : X m n, Ω × Ω → Label (Setting m n) (Outcome m n) x) (hL : IsFiducialLabels S L)
    (O : Finset (X m n)) (hO : Interior O) :
    Submodule.span ℝ
        (Set.range fun s : (∀ x, Label (Setting m n) (Outcome m n) x) =>
          (actualCausaloid S L).state M O s) = ⊤ ∧
    Fiducial (regionTable M O) ((actualCausaloid S L).fidSet O) := by
  classical
  obtain ⟨P,hP,hsep⟩ := four_projector_process_tomography
  exact clump_fiducial_from_test_table M S L hL O
    (clumping_computes_probabilities ρ hρ M hM S L hL O) (score P S)
    (test_columns_independent S P hsep)
    (realize ρ hρ M hM S L hL O hO P (fun i => (hP i).1.isHermitian)
      (fun i => (hP i).2.2.1) (fun i => (hP i).2.2.2))
