-- Prove2me | solution 1 for DynApproxIdx.Main.indexed_errata_slice_edits
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-09T17:22:10.628621+00:00
-- url     : https://prove2.me/submissions/c06c9a92-53a1-4340-939b-320eb9c69374

import Definitions.hex_43.hex_1e.Def_DynApproxIdx_Main_ErrataSliceEdits
import Theorems.hex_ab.hex_1e.Thm_DynApproxIdx_Main_indexed_errata_slice_lce
open DynApproxIdx.Main ErrataSliceLCE ErrataSliceEdits ErrataDivergence IndexedFragmentKeys NamedFragmentLCE
private abbrev Allowed (base : ℕ → Word) (v : View) := ∀ s∈v, valid base s
private theorem vword (base : ℕ → Word) (s : ErrataSliceLCE.Slice) (v : valid base s) :
    (word base s).length=s.size := by unfold valid at v;simp [word];omega
private theorem cut_count (s : View) (n : ℕ) :
    (cut s n).1.length+(cut s n).2.length ≤ s.length+1 ∧
    (cut s n).1.length ≤ s.length ∧ (cut s n).2.length ≤ s.length := by
  induction s generalizing n with
  | nil => simp [cut]
  | cons s ss ih =>
    rw [cut]
    split <;> (try split) <;> simp only [List.length_cons,List.length_nil,Prod.fst,Prod.snd] <;> have := ih (n-s.size) <;> omega
private theorem cut_spec (base : ℕ → Word) (s : View) (n : ℕ) (v : Allowed base s) :
    spell base (cut s n).1=(spell base s).take n ∧ spell base (cut s n).2=(spell base s).drop n ∧
    Allowed base (cut s n).1 ∧ Allowed base (cut s n).2 := by
  induction s generalizing n with
  | nil => simp [cut,spell,Allowed]
  | cons x xs ih =>
    have vx := v x (by simp)
    have rest : Allowed base xs := fun p hp => v p (by simp [hp])
    have len := vword _ _ vx
    rw [cut]
    split
    · rename_i h;subst n; simp [spell,Allowed,vx];exact rest
    · rename_i nz
      split
      · rename_i lt
        refine ⟨?_,?_,?_,?_⟩
        · change _=((word base x)++spell base xs).take n
          rw [List.take_append_of_le_length (by omega)]
          simp [spell,word,List.take_take,Nat.min_eq_left (Nat.le_of_lt lt)]
        · change _=((word base x)++spell base xs).drop n
          rw [List.drop_append,len,Nat.sub_eq_zero_of_le (Nat.le_of_lt lt),List.drop_zero]
          simp [spell,word,List.drop_take,List.drop_drop,Nat.add_comm]
        · intro p hp
          simp only [List.mem_singleton] at hp;subst p;unfold valid at vx ⊢; dsimp;omega
        · intro p hp
          rcases List.mem_cons.mp hp with rfl|hp
          · unfold valid at vx ⊢;dsimp;omega
          · exact rest _ hp
      · rename_i le
        obtain ⟨a,b,c,e⟩ := ih (n-x.size) rest
        refine ⟨?_,?_,?_,e⟩
        · change word base x++spell base (cut xs (n-x.size)).1=((word base x)++spell base xs).take n
          rw [a,List.take_append,len,List.take_of_length_le (by omega : (word base x).length ≤ n)]
        · change _=((word base x)++spell base xs).drop n
          rw [b,List.drop_append,len,List.drop_eq_nil_of_le (by omega : (word base x).length ≤ n),List.nil_append]
        · intro p hp;rcases List.mem_cons.mp hp with rfl|hp
          · exact vx
          · exact c _ hp
private theorem first_spec (base : ℕ → Word) (v : View) (ok : Allowed base v) :
    (first v).map (word base) = (spell base v).head?.map (fun c => [c]) ∧
    ∀ x∈first v,valid base x := by
  induction v with
  | nil => simp [first,spell]
  | cons x xs ih =>
    have vx := ok x (by simp)
    have len := vword base x vx
    have vi := ih (fun z hz => ok z (by simp [hz]))
    by_cases h : x.size=0
    · have e := List.length_eq_zero_iff.mp (len.trans h)
      simpa [first,h,spell,e] using vi
    · unfold valid at vx
      cases w : (base x.doc).drop x.start with
      | nil =>
        have emp : word base x=[] := by simp [word,w]
        simp [emp] at len;omega
      | cons c cs =>
        cases g : x.size with
        | zero => contradiction
        | succ k =>
          simp [first,h,spell,word,w,g]
          unfold valid;dsimp;omega
private def semantic (m : Mode) : Word → Word → List Word :=
  match m with
  | .copies => copies
  | .patterns => patterns
  | .corrected => SubstitutionErrata.corrected
private theorem edits_spec (base : ℕ → Word) (m : Mode) (ref w : View)
    (vr : Allowed base ref) (vw : Allowed base w) (d : ℕ)
    (eq : d=lcp (spell base ref) (spell base w)) :
    ((edits m d ref w).map (spell base) = semantic m (spell base ref) (spell base w)) ∧
    ∀ u∈edits m d ref w, Allowed base u ∧ u.length ≤ w.length+2 := by
  let pre := (cut w d).1
  let post := (cut w d).2
  let tail := (cut post 1).2
  let rs := (cut ref d).2
  obtain ⟨hpre,hpost,vpre,vpost⟩ := cut_spec base w d vw
  obtain ⟨_,hrs,_,vrs⟩ := cut_spec base ref d vr
  obtain ⟨_,htail,_,vtail⟩ := cut_spec base post 1 vpost
  have ⟨size,_,_⟩ := cut_count w d
  have sizeTail := (cut_count post 1).2.2
  change pre.length+post.length ≤ w.length+1 at size
  change tail.length ≤ post.length at sizeTail
  change spell base pre=_ at hpre
  change spell base post=_ at hpost
  change spell base rs=_ at hrs
  change spell base tail=_ at htail
  obtain ⟨fref,v1⟩ := first_spec base rs vrs
  obtain ⟨fpost,_⟩ := first_spec base post vpost
  rw [hrs] at fref
  rw [hpost] at fpost htail
  constructor
  · have join (a b : View) : spell base (a++b)=spell base a++spell base b := by simp [spell]
    have cons (a : ErrataSliceLCE.Slice) (b : View) : spell base (a::b)=word base a++spell base b := rfl
    change (emit m pre post tail (first rs) (first post)).map (spell base)=_
    cases m <;>
      simp only [semantic,copies,patterns,SubstitutionErrata.corrected,←eq] <;>
      cases ar : first rs <;> cases ap : first post <;>
      cases br : (spell base ref).drop d <;> cases bp : (spell base w).drop d <;>
      simp only [ar,ap,br,bp,Option.map_some,Option.map_none,List.head?_cons,List.head?_nil,
        Option.some.injEq,reduceCtorEq] at fref fpost <;>
      simp_all only [emit,List.map_cons,List.map_nil,join,cons,List.cons_append,List.nil_append,
        List.drop_succ_cons,List.drop_zero,List.drop_nil,show spell base []=[] by rfl,List.append_nil]
  · have combine (a b : View) (u : ErrataSliceLCE.Slice) (ca : Allowed base a)
        (cb : Allowed base b) (cu : valid base u) : Allowed base (a++u::b) := by
      intro z hz;rcases List.mem_append.mp hz with h|h
      · exact ca z h
      · rcases List.mem_cons.mp h with rfl|h
        · exact cu
        · exact cb z h
    have vp : Allowed base (pre++tail) := fun z hz => (List.mem_append.mp hz).elim (vpre z) (vtail z)
    intro u hu
    change u ∈ emit m pre post tail (first rs) (first post) at hu
    cases ar : first rs with
    | none => simp [ar,emit] at hu
    | some c =>
      have vc := v1 c (by simp [ar])
      have a := combine pre post c vpre vpost vc
      have b := combine pre tail c vpre vtail vc
      have e := combine pre [] c vpre (by simp [Allowed]) vc
      cases ap : first post <;> cases m <;> simp [emit,ar,ap] at hu <;>
        first | subst u | rcases hu with (rfl|rfl|rfl)
      all_goals constructor
      all_goals first | assumption | (simp only [List.length_append,List.length_cons,List.length_nil];omega)
theorem solution (base : ℕ → Word) (ops : List FragmentPass) (names : List ParseSymbol)
    (coverage : ∀ i, ∀ s∈symbols (build ((base i).map ParseSymbol.letter) ops), s∈names)
    (ref w : View) (vr : ∀ x∈ref,valid base x) (vw : ∀ y∈w,valid base y) :
    let cmp := compareAt (indexOf ops names base) (fun i => (base i).length)
    let d := (scan cmp (ref.length+w.length) ref w).1
    let out := fun mode => edits mode d ref w
    (out .copies).map (spell base)=copies (spell base ref) (spell base w) ∧
    (out .patterns).map (spell base)=patterns (spell base ref) (spell base w) ∧
    (out .corrected).map (spell base)=SubstitutionErrata.corrected (spell base ref) (spell base w) ∧
    (∀ m, ∀ u∈out m, (∀ x∈u,valid base x) ∧ u.length ≤ w.length+2) ∧
    (∀ n, spell base (cut w n).2=(spell base w).drop n ∧ (cut w n).2.length ≤ w.length) := by
  intro cmp d out
  have h := (indexed_errata_slice_lce base ops names coverage ref w vr vw).1
  have p := fun m => edits_spec base m ref w vr vw d h
  exact ⟨(p .copies).1,(p .patterns).1,(p .corrected).1,fun m => (p m).2,
    fun n => ⟨(cut_spec base w n vw).2.1,(cut_count w n).2.2⟩⟩
