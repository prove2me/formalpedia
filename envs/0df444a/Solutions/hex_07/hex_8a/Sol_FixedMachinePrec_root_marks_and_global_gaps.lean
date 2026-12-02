-- Prove2me | solution 1 for FixedMachinePrec.root_marks_and_global_gaps
-- status  : ACCEPTED   (prove)
-- author  : @kj
-- created : 2026-12-01T13:14:59.174632+00:00
-- url     : https://prove2.me/submissions/012b35a4-2763-42f2-bb3f-a3cebc322daf

import Definitions.hex_68.hex_1a.Def_FixedMachinePrec_Formula
import Definitions.hex_61.hex_1e.Def_FixedMachinePrec_Hierarchy
import Definitions.hex_76.hex_f0.Def_FixedMachinePrec_Separator
import Theorems.hex_6c.hex_1f.Thm_FixedMachinePrec_common_cutoff_actual_walk
import Theorems.hex_64.hex_15.Thm_FixedMachinePrec_lemma_7_3

open FixedMachinePrec



private theorem full_count {N m} {p : Fin N → Fin N → Prop} {W S} (hs : IsFullSchedule p m W S) : W.card = m*S.length := by
  obtain ⟨hslot,hdis,hu,horder⟩ := hs
  clear horder
  rw [← hu]; clear hu
  induction S with
  | nil => simp
  | cons a s ih =>
    have hd := List.pairwise_cons.mp hdis
    have dj : Disjoint a (s.foldr (· ∪ ·) ∅) := by
      have aux (l : List (Finset (Fin N))) (h : ∀ b ∈ l, Disjoint a b) : Disjoint a (l.foldr (· ∪ ·) ∅) := by
        induction l with
        | nil => simp
        | cons b l ih => simp [h b (by simp),ih (fun c hc => h c (by simp [hc]))]
      exact aux _ hd.1
    simp only [List.foldr_cons,Finset.card_union_of_disjoint dj,List.length_cons,Nat.mul_add,Nat.mul_one]
    rw [(hslot a (by simp)).1,ih (fun b hb => hslot b (by simp [hb])) hd.2,Nat.add_comm]

private theorem normalized_exists {N} (p : Fin N → Fin N → Prop) (m : ℕ) (U : Finset (Fin N)) (pri : List (Fin N))
    (hm : 3 ≤ m) (hf : ∃ S, IsFullSchedule p m U S) : ∃ S, IsNormalized p m U pri S := by
  classical
  let enum := ((Finset.range (U.card+1)).biUnion fun n => (Finset.univ : Finset (Fin n → Finset (Fin N))).image List.ofFn).filter (IsFullSchedule p m U)
  have mem (S) (hs : IsFullSchedule p m U S) : S ∈ enum := by
    have h := full_count hs
    have hlen : S.length < U.card+1 := by nlinarith
    exact Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨S.length,Finset.mem_range.mpr hlen,Finset.mem_image.mpr ⟨S.get,Finset.mem_univ _,by simp⟩⟩,hs⟩
  obtain ⟨S,hs⟩ := hf
  obtain ⟨Z,hZ,hmin⟩ := Finset.exists_min_image enum (priEnc pri) ⟨S,mem S hs⟩
  exact ⟨Z,(Finset.mem_filter.mp hZ).2,fun T hT => hmin T (mem T hT)⟩



private theorem union_mem {N} (s : List (Finset (Fin N))) (x) : x ∈ unionSlots s ↔ ∃ A ∈ s, x ∈ A := by
  unfold unionSlots; induction s with | nil => simp | cons A s ih => simp [ih]

private theorem slot_time {N} {s : List (Finset (Fin N))} (hd : s.Pairwise Disjoint) {i} (hi : i < s.length) {x} (hx : x ∈ s[i]) : localTime s x = i+1 := by
  unfold localTime
  congr 1
  apply (List.findIdx_eq hi).mpr
  refine ⟨decide_eq_true hx,?_⟩
  intro j hj; simp only [decide_eq_false_iff_not]
  exact fun h => Finset.disjoint_left.mp (List.pairwise_iff_getElem.mp hd j i (hj.trans hi) hi hj) h hx

private theorem location {N} {s : List (Finset (Fin N))} {x} (hx : x ∈ unionSlots s) :
    ∃ (i : ℕ) (hi : i < s.length), x ∈ s[i] := by
  obtain ⟨A,hA,hx⟩ := (union_mem _ _).mp hx
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hA
  exact ⟨i,hi,hx⟩

private theorem between_mem {N} {S : List (Finset (Fin N))} (hd : S.Pairwise Disjoint) (a b x) :
    x ∈ slotsBetween S a b ↔ x ∈ unionSlots S ∧ a < localTime S x ∧ localTime S x < b := by
  simp only [slotsBetween,Finset.mem_biUnion,Finset.mem_filter,Finset.mem_range]
  constructor
  · rintro ⟨i,⟨hi,ha,hb⟩,hx⟩
    rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi] at hx
    exact ⟨(union_mem _ _).mpr ⟨_,List.getElem_mem hi,hx⟩,slot_time hd hi hx ▸ ha,slot_time hd hi hx ▸ hb⟩
  · rintro ⟨hu,ha,hb⟩; obtain ⟨i,hi,hx⟩ := location hu
    exact ⟨i,⟨hi,slot_time hd hi hx ▸ ha,slot_time hd hi hx ▸ hb⟩,by simpa [List.getD_eq_getElem?_getD,hi] using hx⟩


private theorem enumerate_rank {N} (p : Fin N → Fin N → Prop) (rank : Fin N → ℕ) (hr : IsTopoRank p rank) :
    ∃ pri : List (Fin N), IsPriorityList p Finset.univ pri ∧ ∀ k, priorityPrefix pri k = Finset.univ.filter (fun x => rank x ≤ k) := by
  let f (x : Fin N) : Fin N := ⟨rank x - 1,by have := hr.1 x;omega⟩
  have inj : Function.Injective f := by
    intro x y e;apply hr.2.1;have h := congrArg Fin.val e; change rank x - 1 = rank y - 1 at h;have := hr.1 x;have := hr.1 y;omega
  let e := Equiv.ofBijective f ⟨inj,Finite.surjective_of_injective inj⟩
  let pri := List.ofFn e.symm
  have hd : pri.Nodup := List.nodup_ofFn_ofInjective e.symm.injective
  have mem (x : Fin N) : x ∈ pri := List.mem_ofFn.mpr ⟨e x,e.symm_apply_apply x⟩
  have index (x : Fin N) : pri.idxOf x = rank x-1 := by
    have hi : (e x).val < pri.length := by simpa [pri] using (e x).isLt
    have he : pri[(e x).val] = x := by simp [pri]
    have eq := hd.idxOf_getElem _ hi
    rw [he] at eq;exact eq
  refine ⟨pri,⟨hd,Finset.eq_univ_of_forall (fun x => List.mem_toFinset.mpr (mem x)),?_⟩,?_⟩
  · intro x _ y _ h;rw [index,index];have := hr.2.2 x y h;have := hr.1 x;omega
  · intro k;ext x;rw [Finset.mem_filter];simp only [Finset.mem_univ,true_and,priorityPrefix,List.mem_toFinset,List.mem_take_iff_idxOf_lt (mem x),index];have := hr.1 x;omega

private theorem chain_on_boundaries {α} {R : α → α → Prop} {l : List α} (hl : l.IsChain R) {a b} (hab : (a,b) ∈ l.zip l.tail) : R a b := by
  cases l with
  | nil => simp at hab
  | cons z zs =>
    induction zs generalizing z with
    | nil => simp at hab
    | cons w ws ih =>
      rcases List.mem_cons.mp hab with eq | h
      · cases eq;exact (List.isChain_cons_cons.mp hl).1
      · exact ih _ (List.isChain_cons_cons.mp hl).2 h

theorem solution {N : ℕ} (m : ℕ) (p : Fin N → Fin N → Prop) [DecidableRel p] (hm : 3 ≤ m) (hN : 0 < N)
    (hp : IsStrictOrder' p) (rank : Fin N → ℕ) (hr : IsTopoRank p rank)
    (hf : ∃ S, IsFullSchedule p m Finset.univ S) :
    ∃ (S : List (Finset (Fin N))) (marks : List ℕ), IsFullSchedule p m Finset.univ S ∧
      marks.head? = some 1 ∧ marks.getLast? = some S.length ∧ marks.Pairwise (· < ·) ∧
      (∀ t ∈ marks, 1 ≤ t ∧ t ≤ S.length ∧ slotsBetween S 0 t ∈ family p rank m 3) ∧
      marks.IsChain (fun a b => ∃ k ≤ N, let L := Finset.univ.filter (fun x => rank x ≤ k)
        Separates p S L a ∧ Separates p S L b) ∧
      (∀ A ∈ gaps S marks, A ∈ family p rank m 7) := by
  classical
  obtain ⟨pri,hpri,cut⟩ := enumerate_rank p rank hr
  obtain ⟨S,hz⟩ := normalized_exists p m Finset.univ pri hm hf
  have full := hz.1
  let low (k : ℕ) := Finset.univ.filter (fun x => rank x ≤ k)
  let R := fun a b => ∃ k ≤ N, Separates p S (low k) a ∧ Separates p S (low k) b
  have hu : unionSlots S = Finset.univ := full.2.2.1
  have positive : 1 ≤ S.length := by
    have h := full_count full;simp only [Finset.card_univ,Fintype.card_fin] at h;by_contra! hn;simp [show S.length=0 by omega] at h;omega
  have span (x : Fin N) : 1 ≤ localTime S x ∧ localTime S x ≤ S.length := by
    obtain ⟨i,hi,h⟩ := location (s := S) (x := x) (by rw [hu];simp)
    rw [slot_time full.2.1 hi h];omega
  have e0 : low 0 = ∅ := by ext x;simp [low];have := hr.1 x;omega
  have eN : low N = Finset.univ := by ext x;simp [low,(hr.1 x).2]
  have start : Separates p S (low 0) 1 := by
    unfold Separates;rw [e0,hu];refine ⟨⟨Finset.empty_subset _,by simp⟩,le_rfl,positive,?_,by simp⟩
    intro x _ h; exact False.elim (h.not_ge (span x).1)
  have finish : Separates p S (low N) S.length := by
    unfold Separates;rw [eN,hu];refine ⟨⟨by rfl,by simp⟩,positive,le_rfl,by simp,?_⟩
    intro x _ h;exact False.elim (h.not_ge (span x).2)
  let OK (l : List ℕ) := l.head? = some 1 ∧ l.Pairwise (· < ·) ∧ l.IsChain R ∧ ∀ t ∈ l, ∃ k ≤ N, Separates p S (low k) t
  have extend {l : List ℕ} {a b} (ok : OK l) (last : l.getLast? = some a) (ab : a < b) (link : R a b) : OK (l ++ [b]) := by
    obtain ⟨head,sort,chain,cuts⟩ := ok
    have ne : l ≠ [] := by rintro rfl;contradiction
    have upper (x) (hx : x ∈ l) : x ≤ a := by
      obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hx
      have len : 0 < l.length := List.length_pos_iff.mpr ne
      have e : l[l.length-1] = a := by simpa [List.getLast?_eq_getElem?,len] using last
      rw [← e];by_cases eq : i=l.length-1
      · simp [eq]
      · exact (List.pairwise_iff_getElem.mp sort i (l.length-1) hi (by omega) (by omega)).le
    refine ⟨by simp [List.head?_append,head],List.pairwise_append.mpr ⟨sort,by simp,?_⟩,chain.append (by simp) (by simpa [last] using link),?_⟩
    · intro x hx y hy; obtain rfl := List.mem_singleton.mp hy;exact (upper x hx).trans_lt ab
    · intro t ht;rcases List.mem_append.mp ht with h|h
      · exact cuts t h
      · obtain rfl := List.mem_singleton.mp h;obtain ⟨k,hk,_,hb⟩ := link;exact ⟨k,hk,hb⟩
  have build (k : ℕ) (hk : k ≤ N) : ∃ l a, OK l ∧ l.getLast? = some a ∧ Separates p S (low k) a := by
    induction k with
    | zero => exact ⟨[1],1,⟨rfl,by simp,by simp,by simpa using (show ∃ u ≤ N, Separates p S (low u) 1 from ⟨0,by omega,start⟩)⟩,rfl,start⟩
    | succ k ih =>
      obtain ⟨l,a,ok,la,ha⟩ := ih (by omega)
      obtain ⟨b,ab,hb,hb'⟩ := common_cutoff_actual_walk m p hp _ pri hpri S hz k a (by simp;omega) (cut k ▸ ha)
      rw [cut k] at hb;rw [cut (k+1)] at hb'
      rcases ab.eq_or_lt with rfl|ab
      · exact ⟨l,a,ok,la,hb'⟩
      · exact ⟨l++[b],b,extend ok la ab ⟨k,by omega,ha,hb⟩,by simp,hb'⟩
  obtain ⟨l,a,ok,last,ha⟩ := build N le_rfl
  obtain ⟨marks,ok,ending⟩ : ∃ l, OK l ∧ l.getLast? = some S.length := by
    rcases ha.2.2.1.eq_or_lt with e|lt
    · exact ⟨l,ok,last.trans (congrArg some e)⟩
    · exact ⟨l++[S.length],extend ok last lt ⟨N,le_rfl,ha,finish⟩,by simp⟩
  have repr {X k} : X ∈ family p rank m k ↔ ∃ f : Formula N, f.Valid m ∧ f.leaves ≤ k ∧ f.eval p rank=X := by simp [family]
  have nodecut {t} (ht : t ∈ marks) : 1 ≤ t ∧ t ≤ S.length ∧ slotsBetween S 0 t ∈ family p rank m 3 := by
    obtain ⟨k,hk,hsep⟩ := ok.2.2.2 t ht
    have rt := hsep.2.1;have u := hsep.2.2.1
    let A := S.getD (t-1) ∅
    have ix : t-1 < S.length := by omega
    have acard : A.card = m := by simpa [A,List.getD_eq_getElem?_getD,ix] using (full.1 _ (List.getElem_mem ix)).1
    have cert := (lemma_7_3 m hm p hp _ S full (List.ne_nil_of_length_pos positive) (low k) (low k) t hsep (by simp)).1
    simp only [Finset.univ_inter] at cert
    let f : Formula N := .union (.atom (.pred A)) (.inter (.compl (.atom (.rankSuffix (k+1)))) (.compl (.atom (.weakSucc A))))
    refine ⟨rt,u,repr.mpr ⟨f,⟨acard,⟨⟨by omega,by omega⟩,acard⟩⟩,by rfl,?_⟩⟩
    rw [cert];ext x;simp [sepFormula,f,A,Formula.eval,Atom.eval,Atom.rankSuffixSet,low]
  refine ⟨S,marks,full,ok.1,ending,ok.2.1,(fun _ h => nodecut h),ok.2.2.1,?_⟩
  intro A ha
  obtain ⟨⟨a,b⟩,hab,rfl⟩ := List.mem_map.mp ha
  let bs := 0 :: marks ++ [S.length+1]
  have abIn : (a,b) ∈ bs.zip bs.tail := hab
  let valid (a b : ℕ) := (a=0 ∧ b=1) ∨ (a∈marks ∧ b∈marks ∧ a<b) ∨ (a=S.length ∧ b=S.length+1)
  have boundary : bs.IsChain valid := by
    apply List.isChain_cons.mpr;constructor
    · intro y hy; simp [List.head?_append,ok.1] at hy;subst y;exact Or.inl ⟨rfl,rfl⟩
    · refine List.IsChain.append ?_ (by simp) ?_
      · apply List.isChain_iff_getElem.mpr
        intro i h;apply Or.inr;left;exact ⟨List.getElem_mem (by omega),List.getElem_mem h,List.pairwise_iff_getElem.mp ok.2.1 i (i+1) (by omega) h (by omega)⟩
      · intro x hx y hy; simp [ending] at hx;simp at hy;exact Or.inr (Or.inr ⟨hx.symm,by omega⟩)
  have empty {a b : ℕ} (eq : b=a+1) : slotsBetween S a b ∈ family p rank m 7 := by
    have e : slotsBetween S a b = ∅ := by ext x;simp [slotsBetween];intro i hi la lb;omega
    exact e ▸ repr.mpr ⟨.atom .empty,trivial,by simp [Formula.leaves],rfl⟩
  rcases chain_on_boundaries boundary abIn with ⟨rfl,rfl⟩|⟨am,bm,lt⟩|⟨rfl,rfl⟩
  · exact empty rfl
  · obtain ⟨ap,au,fa⟩ := nodecut am; obtain ⟨_,_,fb⟩ := nodecut bm
    obtain ⟨u,vu,lu,eu⟩ := repr.mp fa; obtain ⟨v,vv,lv,ev⟩ := repr.mp fb
    let z := S.getD (a-1) ∅
    have ix : a-1<S.length := by omega
    have card : z.card=m := by simpa [z,List.getD_eq_getElem?_getD,ix] using (full.1 _ (List.getElem_mem ix)).1
    refine repr.mpr ⟨.inter v (.compl (.union u (.atom (.boundary z)))),⟨vv,vu,card⟩,show v.leaves+(u.leaves+1)≤7 by omega,?_⟩
    ext x
    obtain ⟨i,hi,hx⟩ := location (s := S) (x := x) (by rw [hu];simp)
    have htime := slot_time full.2.1 hi hx
    have az : x ∈ z ↔ localTime S x=a := by
      simp only [z,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem ix,Option.getD_some]
      constructor
      · intro h;exact (slot_time full.2.1 ix h).trans (by omega)
      · intro e
        have ii : i=a-1 := by omega
        simpa only [ii] using hx
    simp only [Formula.eval,eu,ev,Atom.eval,Finset.mem_inter,Finset.mem_sdiff,Finset.mem_union,Finset.mem_univ,true_and,between_mem full.2.1,hu,az];omega
  · exact empty rfl
