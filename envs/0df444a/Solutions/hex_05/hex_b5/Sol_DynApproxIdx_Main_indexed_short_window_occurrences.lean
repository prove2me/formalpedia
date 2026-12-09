-- Prove2me | solution 1 for DynApproxIdx.Main.indexed_short_window_occurrences
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-09T18:22:52.725479+00:00
-- url     : https://prove2.me/submissions/f5aaef59-4465-4fdc-8458-630d01d7fe05

import Definitions.hex_37.hex_d1.Def_DynApproxIdx_Main_ShortWindowMatcher
import Theorems.hex_e2.hex_06.Thm_DynApproxIdx_Main_indexed_named_fragment_lce
import Theorems.hex_fc.hex_09.Thm_DynApproxIdx_Main_greedy_prefix_edit_search
import Definitions.hex_71.hex_89.Def_DynApproxIdx_Main_SubstitutionErrata

open DynApproxIdx.Main DynApproxIdx.Main.ShortWindow DynApproxIdx.Main.IndexedFragmentKeys DynApproxIdx.Main.NamedFragmentLCE
open DynApproxIdx.Main.ErrataDivergence DynApproxIdx.Main.GreedyPrefix DynApproxIdx.Main.SubstitutionErrata
open HammingSumset729.Approximation PMEdits.Main
private theorem append_step {u v : ℤ × ℤ} {A : List (ℤ × ℤ)}
    (h : IsAlignment 0 u.1 0 u.2 A) (s : IsStep u v) : IsAlignment 0 v.1 0 v.2 (A ++ [v]) := by
  obtain ⟨hh,hl,hch⟩ := h
  refine ⟨by simp [List.head?_append,hh], by simp [List.getLast?_append], ?_⟩
  apply List.isChain_append.mpr
  refine ⟨hch,by simp,?_⟩
  simpa [hl] using s

private theorem axis_alignment (n m : ℕ) : ∃ A, IsAlignment 0 n 0 m A := by
  have horizontal (n : ℕ) : ∃ A, IsAlignment 0 n 0 0 A := by
    induction n with
    | zero => exact ⟨[(0,0)], by simp [IsAlignment]⟩
    | succ i ih =>
      obtain ⟨A,h⟩ := ih
      exact ⟨_,append_step (u := (i,0)) (v := (↑(i+1 : ℕ),0)) h (Or.inl (by simp))⟩
  induction m with
  | zero => exact horizontal n
  | succ j ih =>
    obtain ⟨A,h⟩ := ih
    exact ⟨_,append_step (u := (n,j)) (v := (n,↑(j+1 : ℕ))) h (Or.inr (Or.inl (by simp)))⟩

private theorem offset_cost (f g : ℤ → ℕ) (u v : ℤ × ℤ) (l : List (ℤ × ℤ))
    (hl : (u::l).getLast? = some v) (hc : (u::l).IsChain IsStep) :
    (v.1-u.1) - (v.2-u.2) ≤ (alnCost f g (u::l) : ℤ) ∧
    (v.2-u.2) - (v.1-u.1) ≤ (alnCost f g (u::l) : ℤ) := by
  induction l generalizing u with
  | nil =>
    have hv : u = v := by simpa using hl
    simp [hv,alnCost,edges]
  | cons w t ih =>
    obtain ⟨step, tail⟩ := List.isChain_cons_cons.mp hc
    obtain ⟨left,right⟩ := ih w (by simpa using hl) tail
    have hcst : alnCost f g (u::w::t) = stepCost f g u w + alnCost f g (w::t) := by
      simp [alnCost,edges]
    rw [hcst, Nat.cast_add]
    rcases step with rfl | rfl | rfl
    · simp [stepCost] at *
      omega
    · simp [stepCost] at *
      omega
    · have hpos := Int.natCast_nonneg (stepCost f g u (u.1+1,u.2+1))
      dsimp at *
      omega

private theorem length_bounds (P U : List ℕ) : P.length ≤ U.length + ed P U ∧ U.length ≤ P.length + ed P U := by
  obtain ⟨A,hA⟩ := axis_alignment P.length U.length
  have nonempty : Set.Nonempty {c | ∃ A, IsAlignment 0 P.length 0 U.length A ∧
      alnCost (chars P) (chars U) A = c} := ⟨_,A,hA,rfl⟩
  obtain ⟨A,h,cost⟩ := Nat.sInf_mem nonempty
  change alnCost (chars P) (chars U) A = ed P U at cost
  obtain ⟨hh,hl,hch⟩ := h
  cases A with
  | nil => simp at hh
  | cons z zs =>
    have hz : z = (0,0) := by simpa using hh
    subst z
    have hd := offset_cost (chars P) (chars U) (0,0) (P.length,U.length) zs hl hch
    rw [cost] at hd
    dsimp at hd
    omega

private def fragMatch (k : ℕ) (P U : List ℕ) : QKind → Prop
  | .oneE | .allE => ed P U ≤ k
  | .oneH | .allH => U.length = P.length ∧ HammingSumset729.Approximation.distance P U ≤ k

private theorem match_length {k : ℕ} {P U : List ℕ} {κ : QKind} (h : fragMatch k P U κ) :
    P.length ≤ U.length+k ∧ U.length ≤ P.length+k := by
  have gap := length_bounds P U
  cases κ <;> simp only [fragMatch] at h <;> omega

private theorem frag_length (T : List ℕ) (a b : ℕ) (h : b ≤ T.length) :
    (frag T a b).length = b - a := by
  simp [frag]
  omega

private theorem present {k a : ℕ} {P T : List ℕ} {κ : QKind} :
    a ∈ queryPositions k P T κ ↔ ∃ b, a ≤ b ∧ b ≤ T.length ∧ fragMatch k P (frag T a b) κ := by
  have edit : a ∈ Occ k P T ↔ ∃ b, a ≤ b ∧ b ≤ T.length ∧ ed P (frag T a b) ≤ k :=
    ⟨fun h => h.2, fun ⟨b,ha,hb,h⟩ => ⟨ha.trans hb,b,ha,hb,h⟩⟩
  have ham : a ∈ OccH k P T ↔ ∃ b, a ≤ b ∧ b ≤ T.length ∧
      (frag T a b).length = P.length ∧ HammingSumset729.Approximation.distance P (frag T a b) ≤ k := by
    constructor
    · rintro ⟨hlen,hd⟩
      exact ⟨_,Nat.le_add_right a P.length,hlen,by rw [frag_length T _ _ hlen]; omega,hd⟩
    · rintro ⟨b,ha,hb,hl,hr⟩
      rw [frag_length _ _ _ hb] at hl
      have beq : b = a + P.length := by omega
      exact ⟨beq ▸ hb,beq ▸ hr⟩
  cases κ with
  | oneE | allE => exact edit
  | oneH | allH => exact ham

private theorem true_mem {k a : ℕ} {P T : List ℕ} {κ : QKind} :
    a ∈ occurrenceStarts k P T κ ↔ a ∈ queryPositions k P T κ := by
  classical
  simp only [occurrenceStarts, Finset.mem_filter, Finset.mem_range]
  refine ⟨And.right,fun h => ⟨?_,h⟩⟩
  obtain ⟨b,ha,hb,_⟩ := present.mp h
  omega

private theorem frag_nested (T : List ℕ) (lo hi x y : ℕ)
    (hy : y ≤ (frag T lo hi).length) :
    frag (frag T lo hi) x y = frag T (lo+x) (lo+y) := by
  simp only [frag, List.drop_take, List.take_take, List.drop_drop, Nat.add_sub_add_left]
  simp only [frag, List.length_take, List.length_drop] at hy
  rw [min_eq_left (by omega)]

private theorem window_mem {k a lo hi : ℕ} {P T : List ℕ} {κ : QKind} :
    a ∈ windowStarts k P T κ lo hi ↔
      ∃ b, lo ≤ a ∧ a ≤ b ∧ b ≤ min hi T.length ∧ fragMatch k P (frag T a b) κ := by
  classical
  by_cases rangeValid : lo ≤ T.length ∧ lo ≤ hi
  · rw [windowStarts,if_pos rangeValid]
    constructor
    · intro hm
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hm
      obtain ⟨y,hxy,hy,hit⟩ := present.mp (true_mem.mp hx)
      have := frag_nested T lo hi x y hy
      rw [this] at hit
      simp only [frag,List.length_take,List.length_drop] at hy
      exact ⟨lo+y,by omega,by omega,by omega,hit⟩
    · rintro ⟨b,hlo,hab,hb,hit⟩
      have bly : b-lo ≤ (frag T lo hi).length := by simp [frag]; omega
      apply Finset.mem_image.mpr
      refine ⟨a-lo,true_mem.mpr (present.mpr ⟨b-lo,by omega,bly,?_⟩),by omega⟩
      rw [frag_nested T lo hi (a-lo) (b-lo) bly, Nat.add_sub_of_le hlo, Nat.add_sub_of_le (hlo.trans hab)]
      exact hit
  · rw [windowStarts, if_neg rangeValid]
    simp only [Finset.notMem_empty, false_iff, not_exists]
    intro b ⟨hla,hab,hb,_⟩
    omega

private theorem match_spec (p s : Word) (k : ℕ) :
    hits k p s=if p.length ≤ s.length ∧ distance p (s.take p.length) ≤ k then 1 else 0 := by
  induction p generalizing s k with
  | nil => simp [hits,distance]
  | cons x p ih =>
    cases s with
    | nil => simp [hits]
    | cons y s =>
      by_cases h : x=y
      · subst y
        have er : hits k (x::p) (x::s)=hits k p s := by cases k <;> simp [hits]
        have ed : distance (x::p) (x::s.take p.length) = distance p (s.take p.length) := by
          simp [distance]
        simp only [er,List.length_cons,List.take_succ_cons,ed,Nat.add_le_add_iff_right]
        exact ih s k
      · cases k with
        | zero => simp [hits,h,distance]
        | succ k => simpa [hits,h,distance,List.filter_cons] using ih s k

private theorem same_head (k x : ℕ) (p s : Word) : hits k (x::p) (x::s)=hits k p s := by cases k <;> simp [hits]
private theorem empty_pattern (k : ℕ) (s : Word) : hits k [] s=1 := by rw [hits]
private theorem lcp_bound (a b : Word) : lcp a b ≤ min a.length b.length := by
  induction a generalizing b with
  | nil => simp [lcp]
  | cons x a ih =>
    cases b with
    | nil => simp [lcp]
    | cons y b => have ready := ih b;by_cases h : x=y
                  · simp [lcp,h];omega
                  · simp [lcp,h]
private theorem lcp_take (x y : Word) (m n : ℕ) :
    lcp (x.take m) (y.take n)=min (min m n) (lcp x y) := by
  induction x generalizing y m n with
  | nil => simp [lcp]
  | cons a xs ih =>
    cases y with
    | nil => simp [lcp]
    | cons b ys =>
      cases m with
      | zero => simp [lcp]
      | succ m =>
        cases n with
        | zero => simp [lcp]
        | succ n => by_cases e : a=b
                    · simp [lcp,e,ih];omega
                    · simp [lcp,e]

private theorem strips (x y : Word) : strip x y=(x.drop (lcp x y), y.drop (lcp x y)) := by
  induction x generalizing y with
  | nil => simp [strip,lcp]
  | cons a xs ih =>
    cases y with
    | nil => simp [strip,lcp]
    | cons b ys => by_cases same : a=b <;> simp [strip,lcp,same,ih,Nat.add_comm 1]

private theorem left_stripped (x y : Word) (k : ℕ) : hits k (strip x y).1 (strip x y).2=hits k x y := by
  induction x generalizing y with
  | nil => simp [strip]
  | cons a xs ih =>
    cases y with
    | nil => simp [strip]
    | cons b ys => by_cases same : a=b <;> simp [strip,same,ih,same_head]

private theorem strip_head (x y : Word) (a b : ℕ) (u v : Word)
    (eq : strip x y=(a::u,b::v)) : a≠b := by
  induction x generalizing y with
  | nil => simp [strip] at eq
  | cons p ps ih =>
    cases y with
    | nil => simp [strip] at eq
    | cons q qs =>
      by_cases same : p=q
      · apply ih qs;simpa [strip,same] using eq
      · simp only [strip,if_neg same,Prod.mk.injEq,List.cons.injEq] at eq
        exact fun h => same (eq.1.1.trans (h.trans eq.2.1.symm))

private def value (edit : Bool) (k : ℕ) (p s : Word) := if edit then reports k p s else hits k p s

private theorem zero_val (edit : Bool) (p s : Word) :
    value edit 0 p s=if (strip p s).1.isEmpty then 1 else 0 := by
  cases edit with
  | true => rfl
  | false =>
    change hits 0 p s=_
    rw [←left_stripped p s 0]
    cases eq : strip p s with
    | mk x y =>
      cases x with
      | nil => simp [hits]
      | cons a xs =>
        cases y with
        | nil => simp [hits]
        | cons b ys => simp [hits,strip_head p s a b xs ys eq]

private theorem cons_val (edit : Bool) (p s : Word) (k : ℕ) :
    value edit (k+1) p s=match strip p s with
    | ([],_) => 1
    | (_::xs,[]) => if edit then value edit k xs [] else 0
    | (a::xs,b::ys) => if edit then value edit k xs (b::ys)+
        (value edit k (a::xs) ys+value edit k xs ys) else value edit k xs ys := by
  cases edit with
  | true =>
    simp only [value,if_true,reports]
    cases eq : strip p s with | mk x y => cases x <;> cases y <;> simp [Nat.add_assoc]
  | false =>
    change hits (k+1) p s=_
    rw [←left_stripped p s (k+1)]
    cases eq : strip p s with
    | mk x y =>
      cases x with
      | nil => simp [hits]
      | cons a xs =>
        cases y with
        | nil => simp [hits]
        | cons b ys => simp [hits,strip_head p s a b xs ys eq,value]

private theorem drop_prefix (x : Word) (i n : ℕ) (_fit : i ≤ n) :
    (x.take n).drop i=(x.drop i).take (n-i) := by rw [List.drop_take]

/-- A view carries two current raw offsets and all their future capped LCE
answers, as supplied by the two original named indexes. -/
private def View (read : ℕ → ℕ → ℕ × ℕ) (p q : ℕ) (x y : Word) :=
  ∀ i ≤ x.length, ∀ j ≤ y.length,
    min (min (x.length-i) (y.length-j)) (read (p+i) (q+j)).1 = lcp (x.drop i) (y.drop j)

private theorem next_view (read : ℕ → ℕ → ℕ × ℕ) (p q : ℕ) (x y : Word) (vi : View read p q x y)
    (d e : ℕ) (dx : d ≤ x.length) (ey : e ≤ y.length) :
    View read (p+d) (q+e) (x.drop d) (y.drop e) := by
  intro i hi j hj
  rw [List.length_drop] at hi hj
  have t := vi (d+i) (by omega) (e+j) (by omega)
  simpa only [List.length_drop,List.drop_drop,Nat.sub_sub,Nat.add_assoc] using t

private theorem visit_value (edit : Bool) (read : ℕ → ℕ → ℕ × ℕ) (k p q : ℕ) (x y : Word) (vi : View read p q x y) :
    (visit edit read k p q x.length y.length).score=value edit k x y := by
  induction k generalizing p q x y with
  | zero =>
    let d:=lcp x y
    have jump : min (min x.length y.length) (read p q).1=d := by simpa [d] using vi 0 (by omega) 0 (by omega)
    have cap := lcp_bound x y
    change d ≤ min x.length y.length at cap
    rw [visit,zero_val,jump,strips]
    by_cases done : d=x.length
    · change _=if (x.drop d).isEmpty then 1 else 0
      simp [done,charge,stop]
    · have live : ¬(x.drop d).isEmpty := by simp;omega
      change _=if (x.drop d).isEmpty then 1 else 0
      simp [done,live,charge,stop]
  | succ k ih =>
    let d:=lcp x y
    have jump : min (min x.length y.length) (read p q).1=d := by simpa [d] using vi 0 (by omega) 0 (by omega)
    have cap := lcp_bound x y
    change d ≤ min x.length y.length at cap
    have st : strip x y=(x.drop d,y.drop d) := strips x y
    rw [visit,jump,cons_val,st]
    by_cases ex : d=x.length
    · have nil : x.drop d=[] := List.drop_of_length_le (by omega)
      simp [ex,charge,stop]
    · have dx : d < x.length := by omega
      obtain ⟨a,u,xe⟩ : ∃ a u,x.drop d=a::u := by
        cases e : x.drop d with
        | nil => have := congrArg List.length e;simp only [List.length_drop,List.length_nil] at this;omega
        | cons a xs => exact ⟨a,xs,rfl⟩
      have xt : x.drop (d+1)=u := by simpa only [List.tail_drop,List.tail_cons] using congrArg List.tail xe
      have xlength : u.length=x.length-(d+1) := by simpa using (congrArg List.length xt).symm
      by_cases ey : d=y.length
      · have nil : y.drop d=[] := List.drop_of_length_le (by omega)
        have future := next_view read p q x y vi (d+1) d (by omega) (by omega)
        rw [xt,nil,←Nat.add_assoc] at future
        have outcome := ih (p+d+1) (q+d) u [] future
        rw [xlength,List.length_nil] at outcome
        cases edit <;> simp only [if_neg ex,if_pos ey,if_true,if_false,Bool.false_eq_true,xe,nil,charge,stop,outcome]
      · have dy : d < y.length := by omega
        obtain ⟨b,v,ye⟩ : ∃ b v,y.drop d=b::v := by
          cases e : y.drop d with
          | nil => have := congrArg List.length e;simp only [List.length_drop,List.length_nil] at this;omega
          | cons b ys => exact ⟨b,ys,rfl⟩
        have yt : y.drop (d+1)=v := by simpa only [List.tail_drop,List.tail_cons] using congrArg List.tail ye
        have ylength : v.length=y.length-(d+1) := by simpa using (congrArg List.length yt).symm
        have del := next_view read p q x y vi (d+1) d (by omega) (by omega)
        have ins := next_view read p q x y vi d (d+1) (by omega) (by omega)
        have sub := next_view read p q x y vi (d+1) (d+1) (by omega) (by omega)
        rw [xt,ye,←Nat.add_assoc] at del
        rw [xe,yt,←Nat.add_assoc] at ins
        rw [xt,yt,←Nat.add_assoc,←Nat.add_assoc] at sub
        have D := ih _ _ _ _ del
        have I := ih _ _ _ _ ins
        have S := ih _ _ _ _ sub
        have lx := congrArg List.length xe
        have ly := congrArg List.length ye
        simp only [List.length_drop] at lx ly
        rw [xlength,←ly] at D
        rw [←lx,ylength] at I
        rw [xlength,ylength] at S
        cases edit <;> simp only [ex,ey,if_false,if_true,Bool.false_eq_true,xe,ye,charge,combine,D,I,S]

private def treeBound (edit : Bool) : ℕ → ℕ
  | 0 => 1
  | k+1 => if edit then 3*treeBound edit k+1 else treeBound edit k+1

private theorem tree_positive (edit : Bool) (k : ℕ) : 0 < treeBound edit k := by
  cases k <;> cases edit <;> simp [treeBound]

private theorem tree_polynomial (edit : Bool) (k : ℕ) :
    treeBound edit k ≤ (k+1)*(if edit then 3^k else 1) := by
  induction k with
  | zero => cases edit <;> simp [treeBound]
  | succ k ih =>
    cases edit
    · simp [treeBound] at ih ⊢;omega
    · simp only [treeBound,if_true,pow_succ] at ih ⊢
      have positive : 0 < 3^k := by positivity
      nlinarith

private def Budget (s : ShortWindow.Measure) (calls probesPer : ℕ) :=
  s.lookups ≤ calls ∧ s.probes ≤ s.lookups*probesPer

private theorem carry {a : ShortWindow.Measure} {c n b : ℕ} (aOk : Budget a c b) (cur : n ≤ b) :
    Budget (charge a n) (c+1) b := by
  obtain ⟨len,probes⟩ := aOk
  simp only [Budget,charge,Nat.add_mul,Nat.one_mul];omega
private theorem empty_budget (ans : Bool) (n b : ℕ) : Budget (stop ans) n b := by simp [Budget,stop]
private theorem raise {s : ShortWindow.Measure} {c d b : ℕ} (ok : Budget s c b) (le : c ≤ d) :
    Budget s d b := ⟨ok.1.trans le,ok.2⟩
private theorem plus {s t : ShortWindow.Measure} {a c b : ℕ} (h : Budget s a b) (g : Budget t c b) :
    Budget (combine s t) (a+c) b := by
  obtain ⟨sl,sp⟩ := h
  obtain ⟨tl,tp⟩ := g
  simp only [Budget,combine,Nat.add_mul];omega

private theorem visit_work (edit : Bool) (read : ℕ→ℕ→ℕ×ℕ) (B : ℕ) (bound : ∀ p q,(read p q).2 ≤ B)
    (k p q m n : ℕ) : Budget (visit edit read k p q m n) (treeBound edit k) B := by
  induction k generalizing p q m n with
  | zero =>
    rw [visit,treeBound]
    apply carry (c:=0) _ (bound p q)
    split <;> exact empty_budget _ _ _
  | succ k ih =>
    rw [visit,treeBound]
    cases edit with
    | false =>
      simp only [Bool.false_eq_true,if_false]
      apply carry _ (bound p q)
      split
      · exact empty_budget _ _ _
      · split
        · exact empty_budget _ _ _
        · exact ih .. 
    | true =>
      simp only [if_true]
      apply carry _ (bound p q)
      split
      · exact empty_budget _ _ _
      · split
        · exact raise (ih ..) (by omega)
        · exact raise (plus (ih ..) (plus (ih ..) (ih ..))) (by omega)

private theorem seek_length (fuel lo n : ℕ) (test : ℕ→Bool) :
    (TerminalPrefixSearch.seek fuel lo n test).2.length ≤ fuel := by
  induction fuel generalizing lo n with
  | zero => simp [TerminalPrefixSearch.seek]
  | succ fuel ih =>
    cases n with
    | zero => simp [TerminalPrefixSearch.seek]
    | succ n =>
      simp only [TerminalPrefixSearch.seek,List.length_cons,Nat.add_le_add_iff_right]
      split <;> exact ih ..

private theorem in_bounds (A B : NamedIndex) (m n p q : ℕ) :
    (ShortWindow.lce A B m n p q).2 ≤ Nat.clog 2 (m+1) :=
  (seek_length ..).trans (Nat.clog_mono_right 2 (by omega))

private theorem eligible (m k lo hi a : ℕ) :
    a∈candidates m k lo hi ↔ lo ≤ a ∧ a+(m-k) ≤ hi := by
  by_cases ok : lo+(m-k) ≤ hi
  · rw [candidates,if_pos ok]
    simp only [List.mem_map,List.mem_range]
    exact ⟨fun ⟨i,cap,eq⟩ => ⟨by omega,by omega⟩,fun ⟨l,r⟩ => ⟨a-lo,by omega,by omega⟩⟩
  · simp [candidates,ok];omega

private theorem candidates_once (m k lo hi : ℕ) : (candidates m k lo hi).Nodup := by
  unfold candidates
  split
  · exact List.nodup_range.map (fun _ _ h => Nat.add_left_cancel h)
  · simp

private theorem short_size (m k lo hi : ℕ) (hk : k < m) (narrow : hi-lo ≤ m+3*k) :
    (candidates m k lo hi).length ≤ 4*k+1 := by
  unfold candidates
  split <;> simp only [List.length_map,List.length_range,List.length_nil] <;> omega

private theorem cutLCP (a b : Word) (n : ℕ) :
    lcp a (b.take n)=min n (lcp a b) := by
  have t := lcp_take a b a.length n
  have h := lcp_bound a b
  rw [List.take_length] at t
  omega

private theorem real_view (P T : Word) (read : ℕ→ℕ→ℕ×ℕ)
    (correct : ∀ i ≤ P.length, ∀ j ≤ T.length, (read i j).1=lcp (P.drop i) (T.drop j))
    (a e : ℕ) (ae : a ≤ e) (et : e ≤ T.length) :
    View read 0 a P (frag T a e) := by
  intro i hi j hj
  have len := frag_length T a e et
  rw [len] at hj ⊢
  rw [Nat.zero_add,correct i hi (a+j) (by omega)]
  simp only [frag,List.drop_take,List.drop_drop,cutLCP]
  have bound := lcp_bound (P.drop i) (T.drop (a+j))
  simp only [List.length_drop] at bound
  omega

private theorem value_prefix (κ : QKind) (k : ℕ) (p s : Word) :
    0 < value (canEdit κ) k p s ↔ ∃ z ≤ s.length, fragMatch k p (s.take z) κ := by
  cases κ with
  | oneE | allE => exact (greedy_prefix_edit_search k p s).1
  | oneH | allH =>
    change 0 < hits k p s ↔ _
    rw [match_spec]
    constructor
    · intro yes
      split at yes
      · next good => exact ⟨p.length,good.1,List.length_take_of_le good.1,good.2⟩
      · omega
    · rintro ⟨z,cap,len,score⟩
      rw [List.length_take_of_le cap] at len
      subst z
      rw [if_pos ⟨cap,score⟩];omega

private theorem prefix_win (κ : QKind) (k a e : ℕ) (P T : Word) (ae : a ≤ e) (et : e ≤ T.length) :
    (∃ z ≤ (frag T a e).length,fragMatch k P ((frag T a e).take z) κ) ↔
      ∃ b, a ≤ b ∧ b ≤ e ∧ fragMatch k P (frag T a b) κ := by
  have len := frag_length T a e et
  have slice (z : ℕ) (fit : z ≤ e-a) : (frag T a e).take z=frag T a (a+z) := by
    simp [frag,List.take_take,min_eq_left fit]
  constructor
  · rintro ⟨z,fit,hit⟩
    rw [slice _ (by omega)] at hit
    exact ⟨a+z,by omega,by omega,hit⟩
  · rintro ⟨b,ab,be,hit⟩
    exact ⟨b-a,by omega,by rw [slice _ (by omega),Nat.add_sub_of_le ab];exact hit⟩

private theorem chosen (xs : List ℕ) (f : ℕ→ShortWindow.Measure) :
    positions (xs.map (fun a => (a,f a)))=xs.filter (fun a => (f a).score>0) := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    by_cases keep : (f a).score>0 <;> simp [positions,keep] at ih ⊢ <;> exact ih

private theorem sum_bound (rows : List (ℕ×ShortWindow.Measure)) (c b : ℕ) (ok : ∀ r∈rows,Budget r.2 c b) :
    (rows.map (fun r => r.2.lookups)).sum ≤ rows.length*c ∧
      (rows.map (fun r => r.2.probes)).sum ≤ (rows.map (fun r => r.2.lookups)).sum*b := by
  induction rows with
  | nil => simp
  | cons r rs ih =>
    obtain ⟨rc,rb⟩ := ok r (by simp)
    obtain ⟨tc,tb⟩ := ih (fun x mem => ok x (by simp [mem]))
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.add_mul,Nat.one_mul];omega

theorem solution (ops : List FragmentPass) (P T : List ℕ) (k lo hi : ℕ) (κ : QKind)
    (hard : k < P.length) (narrow : hi-lo ≤ P.length+3*k) (names : List ParseSymbol)
    (coversP : ∀ s∈symbols (build (P.map ParseSymbol.letter) ops), s∈names)
    (coversT : ∀ s∈symbols (build (T.map ParseSymbol.letter) ops), s∈names) :
    let A:=encode names (build (P.map ParseSymbol.letter) ops)
    let B:=encode names (build (T.map ParseSymbol.letter) ops)
    let rows:=trials κ A B P.length T.length k lo hi
    let out:=positions rows
    let visits:=(rows.map (fun r => r.2.lookups)).sum
    let probes:=(rows.map (fun r => r.2.probes)).sum
    out.Nodup ∧ out.toFinset=windowStarts k P T κ lo hi ∧
      rows.length ≤ 4*k+1 ∧
      visits ≤ (4*k+1)*((k+1)*(if canEdit κ then 3^k else 1)) ∧
      probes ≤ visits*Nat.clog 2 (P.length+1) := by
  let A:=encode names (build (P.map ParseSymbol.letter) ops)
  let B:=encode names (build (T.map ParseSymbol.letter) ops)
  let read:=ShortWindow.lce A B P.length T.length
  let e:=min hi T.length
  let C:=candidates P.length k lo e
  let f:=fun a => visit (canEdit κ) read k 0 a P.length (e-a)
  let rows:=C.map (fun a => (a,f a))
  have eff : e ≤ T.length := min_le_right _ _
  have cert : ∀ i ≤ P.length, ∀ j ≤ T.length, (read i j).1=lcp (P.drop i) (T.drop j) :=
    fun i il j jl => (indexed_named_fragment_lce ops P T i j il jl names coversP coversT).1
  have exactly (a : ℕ) (ae : a ≤ e) :
      0<(f a).score ↔ ∃ b, a ≤ b ∧ b ≤ e ∧ fragMatch k P (frag T a b) κ := by
    have result := visit_value (canEdit κ) read k 0 a P (frag T a e) (real_view P T read cert a e ae eff)
    rw [frag_length _ _ _ eff] at result
    exact (by rw [show (f a).score=_ from result,value_prefix,prefix_win κ k a e P T ae eff])
  have out := chosen C f
  change positions rows=_ at out
  have listGood : (positions rows).Nodup := by rw [out];exact (candidates_once ..).filter _
  have fin : (positions rows).toFinset=windowStarts k P T κ lo hi := by
    ext a
    rw [List.mem_toFinset,out,List.mem_filter,window_mem]
    constructor
    · rintro ⟨cand,yes⟩
      obtain ⟨la,t⟩ := (eligible ..).mp cand
      obtain ⟨b,ab,be,good⟩ := (exactly a (by omega)).mp (by simpa using yes)
      exact ⟨b,la,ab,be,good⟩
    · rintro ⟨b,la,ab,be,good⟩
      change b ≤ e at be
      have gap := match_length good
      rw [frag_length T _ _ (by omega)] at gap
      refine ⟨(eligible ..).mpr ⟨la,by omega⟩,?_⟩
      simpa using (exactly a (by omega)).mpr ⟨b,ab,be,good⟩
  have work (r : ℕ×ShortWindow.Measure) (mem : r∈rows) :
      Budget r.2 ((k+1)*(if canEdit κ then 3^k else 1)) (Nat.clog 2 (P.length+1)) := by
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp mem
    exact raise (visit_work (canEdit κ) read _ (in_bounds A B P.length T.length) k 0 a P.length (e-a))
      (tree_polynomial (canEdit κ) k)
  have size : rows.length ≤ 4*k+1 := by
    change (C.map _).length ≤ _
    rw [List.length_map]
    exact short_size _ _ _ _ hard (by dsimp [e];omega)
  obtain ⟨calls,probes⟩ := sum_bound rows _ _ work
  exact ⟨listGood,fin,size,calls.trans (Nat.mul_le_mul_right _ size),probes⟩
