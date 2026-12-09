-- Prove2me | solution 1 for DynApproxIdx.Main.adjacent_dominating_split
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-09T16:02:08.22837+00:00
-- url     : https://prove2.me/submissions/5801d4c5-e236-4713-8d5c-5f2fa870e0aa

import Definitions.hex_ba.hex_7c.Def_DynApproxIdx_Main_CommonParseSplit
import Theorems.hex_60.hex_8b.Thm_DynApproxIdx_Main_context_insensitive_fragment_cover
import Theorems.hex_4d.hex_fc.Thm_DynApproxIdx_Main_monotone_fragment_levels

open DynApproxIdx.Main PMEdits.Main

private abbrev W := List ParseSymbol
private theorem depth_le (w : W) (ops : List FragmentPass) : fragmentLevel w ops ≤ ops.length := by
  induction ops generalizing w with
  | nil => rfl
  | cons op ops ih =>
    rw [fragmentLevel]
    split
    · exact Nat.zero_le _
    · have r := ih (retainedFragment op w); simp; omega

private theorem vals (s : W) (p : ParseSymbol × ℕ) (hp : p∈parseRuns s) :
    0 < p.2 ∧ p.1∈s := by
  induction s with
  | nil => simp [parseRuns] at hp
  | cons x xs ih =>
    cases eq : parseRuns xs with
    | nil =>
      have ep : p=(x,1) := by simpa [parseRuns,eq] using hp
      simp [ep]
    | cons h tail =>
      obtain ⟨y,n⟩ := h
      by_cases xy : x=y
      · simp only [parseRuns,eq,if_pos xy,List.mem_cons] at hp
        rcases hp with rfl | m
        · simp
        · have e := ih (by simp [eq,m])
          exact ⟨e.1,List.mem_cons_of_mem _ e.2⟩
      · simp only [parseRuns,eq,if_neg xy] at hp
        rcases List.mem_cons.mp hp with rfl | prev
        · simp
        · have e := ih (by simpa [eq] using prev)
          exact ⟨e.1,List.mem_cons_of_mem _ e.2⟩

private def positive (s : W) := ∀ x∈s, 0 < x.spell.length

private theorem keep_positive (op : FragmentPass) (s : W) (all : positive s) : positive (op.apply s) := by
  cases op with
  | runs =>
    intro x h
    obtain ⟨row,mem,rfl⟩ := List.mem_map.mp h
    have e := vals _ _ mem
    simpa [ParseSymbol.spell] using Nat.mul_pos e.1 (all _ e.2)
  | half L =>
    induction s using halfLevel.induct L with
    | case1 => exact all
    | case2 x => exact all
    | case3 x y xs hit ih =>
      change positive (halfLevel L (x::y::xs))
      rw [halfLevel,if_pos hit]
      intro z hz
      rcases List.mem_cons.mp hz with rfl | rest
      · have ht := all x (by simp)
        simpa [ParseSymbol.spell] using Nat.add_pos_left ht y.spell.length
      · apply ih _ z rest
        intro z hz; apply all z; simp [hz]
    | case4 x y xs miss ih =>
      change positive (halfLevel L (x::y::xs))
      rw [halfLevel,if_neg miss]
      intro z hz
      rcases List.mem_cons.mp hz with rfl | rest
      · exact all _ (by simp)
      · apply ih _ z rest
        intro z hz; exact all _ (List.mem_cons_of_mem _ hz)

private theorem layer_pos (L : ℕ → W) (lv n : ℕ) (ops : List FragmentPass)
    (path : CompressionPath L lv ops) (base : positive (L lv)) (bound : n ≤ ops.length) :
    positive (L (lv+n)) := by
  induction ops generalizing lv n with
  | nil =>
    obtain rfl : n=0 := by simpa using bound
    exact base
  | cons op ops ih =>
    cases n with
    | zero => exact base
    | succ n =>
      have atNext : positive (L (lv+1)) := by rw [path.1]; exact keep_positive _ _ base
      have out := ih (lv+1) n path.2 atNext (by simp at bound;omega)
      simpa only [Nat.succ_eq_add_one,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using out

private theorem vletters (P : List ℕ) : (fragmentSpelling (P.map ParseSymbol.letter)).length=P.length := by
  simp [fragmentSpelling,List.flatMap_map,ParseSymbol.spell]

private theorem letter_word (p : List ℕ) (l r : ℕ) (ok : l ≤ r) :
    p=p.take l++frag p l r++p.drop r := by
  have eq := List.take_append_drop (r-l) (p.drop l)
  rw [List.drop_drop,show l+(r-l)=r by omega] at eq
  rw [frag,List.append_assoc,eq,List.take_append_drop]

private theorem cover_location (layer : ℕ → W) (off : ℕ) (pre post : List FragmentPiece) (c : FragmentPiece)
    (h : CoverLocated layer off (pre++c::post)) :
    PieceLocated layer (off+(coverSpelling pre).length) c := by
  induction pre generalizing off with
  | nil => simpa [coverSpelling] using h.1
  | cons f fs ih =>
    simpa [coverSpelling,Nat.add_assoc] using ih _ h.2

private theorem ends_spec (s : W) (i : ℕ) :
    i∈layerRunEnds s ↔ i < s.length ∧ s[i]?≠s[i+1]? := by
  induction s generalizing i with
  | nil => simp [layerRunEnds]
  | cons x xs ih =>
    have zero : 0∉(layerRunEnds xs).map (1+·) := by simp
    cases i with
    | zero =>
      by_cases q : xs.head?=some x
      · simp [layerRunEnds,q,zero,←List.head?_eq_getElem?]
      · simp [layerRunEnds,q,zero,←List.head?_eq_getElem?,Ne.symm q]
    | succ i =>
      have mem : i+1∈(layerRunEnds xs).map (1+·) ↔ i∈layerRunEnds xs := by
        constructor
        · intro h
          obtain ⟨t,tin,eq⟩ := List.mem_map.mp h
          have et : t=i := by omega
          exact et ▸ tin
        · intro h; exact List.mem_map.mpr ⟨i,h,by omega⟩
      by_cases q : xs.head?=some x <;> simp [layerRunEnds,q,mem,ih]

private theorem splits_spec (s : W) (radius i : ℕ) : i∈patternSplitNodes s radius ↔ i < s.length ∧
    ∃ e, (e=0 ∨ e<s.length ∧ s[e]?≠s[e+1]?) ∧ e ≤ i+radius ∧ i ≤ e+radius := by
  simp only [patternSplitNodes,Finset.mem_biUnion,Finset.mem_insert,List.mem_toFinset,ends_spec,
    Finset.mem_filter,Finset.mem_Icc]
  constructor
  · rintro ⟨e,he,⟨low,high⟩,lt⟩
    exact ⟨lt,e,he,by omega,high⟩
  · rintro ⟨lt,e,he,lo,hi⟩
    exact ⟨e,he,⟨by omega,hi⟩,lt⟩


private abbrev vol (s : W) := (fragmentSpelling s).length
@[local simp] private theorem vc (x : ParseSymbol) (s : W) : vol (x::s)=x.spell.length+vol s := by simp [vol,fragmentSpelling]
@[local simp] private theorem va (a b : W) : vol (a++b)=vol a+vol b := by simp [vol,fragmentSpelling]
@[local simp] private theorem vn : vol []=0 := rfl
@[local simp] private theorem vr (x : ParseSymbol) (n : ℕ) : vol (List.replicate n x)=n*x.spell.length := by simp [vol,fragmentSpelling]

private theorem prefix_eq (a b c d : W) (same : a++b=c++d) (pos : positive (a++b))
    (span : vol a=vol c) : a=c := by
  induction a generalizing c with
  | nil =>
    cases c with
    | nil => rfl
    | cons x xs =>
      have e : x∈[]++b := by rw [same]; simp
      have gt := pos x e
      simp only [vn,vc] at span
      omega
  | cons x xs ih =>
    cases c with
    | nil =>
      have gt := pos x (by simp)
      simp only [vn,vc] at span
      omega
    | cons y ys =>
      have row := List.cons.inj same
      obtain rfl : x=y := row.1
      have inner : positive (xs++b) := fun z hz => pos z (List.mem_cons_of_mem _ hz)
      simp only [vc,Nat.add_left_cancel_iff] at span
      exact congrArg (x::·) (ih ys row.2 inner span)

private theorem pair_at (w : W) (positiveW : positive w) (a b : FragmentPiece) (off : ℕ)
    (first : 0 < a.arity ∧ ∃ p q, w=p++a.tokens++q ∧ vol p=off)
    (second : 0 < b.arity ∧ ∃ p q, w=p++b.tokens++q ∧ vol p=off+vol a.tokens) :
    ∃ i, w[i]?=some a.symbol ∧ w[i+1]?=some b.symbol ∧
      vol (w.take (i+1))=off+vol a.tokens := by
  obtain ⟨apos,p,q,aw,firstOff⟩ := first
  obtain ⟨bpos,r,s,bw,secondOff⟩ := second
  have samePrefix : p++a.tokens=r := prefix_eq (p++a.tokens) q r (b.tokens++s)
    (by simpa only [List.append_assoc] using aw.symm.trans bw)
    (by rw [←aw];exact positiveW) (by simp only [va,firstOff,secondOff])
  obtain ⟨n,en⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt apos)
  obtain ⟨m,em⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt bpos)
  let pre := p++List.replicate n a.symbol
  let post := List.replicate m b.symbol++s
  have tok : a.tokens=List.replicate n a.symbol++[a.symbol] := by
    change List.replicate a.arity a.symbol=_
    rw [en]
    symm
    change List.replicate n a.symbol++List.replicate 1 a.symbol=_
    exact List.replicate_append_replicate
  have next : b.tokens=b.symbol::List.replicate m b.symbol := by simp [FragmentPiece.tokens,em,List.replicate_succ]
  have preR : r=pre++[a.symbol] := by rw [←samePrefix,tok]; simp [pre,List.append_assoc]
  have shape : w=pre++a.symbol::b.symbol::post := by rw [bw,preR,next]; simp [post,List.append_assoc]
  refine ⟨pre.length,?_,?_,?_⟩
  · rw [shape,List.getElem?_append_right (by omega : pre.length ≤ pre.length)]
    simp
  · rw [shape,List.getElem?_append_right (by omega : pre.length ≤ pre.length+1)]
    simp
  · have nr : pre.length+1=r.length := by simp [preR]
    rw [nr,bw,List.append_assoc,List.take_append_length]
    exact secondOff

private theorem positive_layer (L : ℕ → W) (ops : List FragmentPass) (v : ℕ) (p : List ℕ)
    (h : CompressionPath L 0 ops) (base : L 0=p.map ParseSymbol.letter) (reach : v ≤ ops.length) :
    positive (L v) := by
  have h0 : positive (L 0) := by
    intro x hx; rw [base] at hx
    obtain ⟨z,_,rfl⟩ := List.mem_map.mp hx
    exact Nat.zero_lt_succ 0
  simpa using layer_pos L 0 v ops h h0 reach

private theorem cover_pair (layer : ℕ → W) (v off : ℕ) (pre post : List FragmentPiece)
    (a b : FragmentPiece) (positiveW : positive (layer v))
    (h : CoverLocated layer off (pre++a::b::post)) (ea : a.level=v) (eb : b.level=v) :
    ∃ i, (layer v)[i]?=some a.symbol ∧ (layer v)[i+1]?=some b.symbol ∧
      vol ((layer v).take (i+1))=(off+(coverSpelling pre).length)+vol a.tokens := by
  have aPut := cover_location layer off pre (b::post) a h
  have bPut := cover_location layer off (pre++[a]) post b (by simpa only [List.append_assoc,List.singleton_append] using h)
  change 0 < a.arity ∧ ∃ x y, layer a.level=x++a.tokens++y ∧ vol x=off+(coverSpelling pre).length at aPut
  rw [ea] at aPut
  change 0 < b.arity ∧ ∃ x y, layer b.level=x++b.tokens++y ∧ vol x=off+(coverSpelling (pre++[a])).length at bPut
  have more : coverSpelling (pre++[a])=coverSpelling pre++fragmentSpelling a.tokens := by simp [coverSpelling]
  rw [eb,more,List.length_append,←Nat.add_assoc] at bPut
  exact pair_at _ positiveW _ _ _ aPut bPut

theorem solution (P X A B : List ℕ) (u t : ℕ × ℕ) (v alpha : ℕ)
    (ops : List FragmentPass) (PL TL : ℕ → List ParseSymbol)
    (p0 : PL 0=P.map ParseSymbol.letter) (t0 : TL 0=(A++X++B).map ParseSymbol.letter)
    (pp : CompressionPath PL 0 ops) (tp : CompressionPath TL 0 ops)
    (pu : u.1 < u.2) (pr : u.2 ≤ P.length) (xt : t.1 < t.2) (xr : t.2 ≤ X.length)
    (copy : frag P u.1 u.2=frag X t.1 t.2)
    (cut : ∀ i < ilen u, ed (frag P 0 (u.2-i)) (frag X 0 (t.2-i))+
      ed (frag P (u.2-i) P.length) (frag X (t.2-i) X.length)=ed P X)
    (two : ∃ head a b tail, fragmentCover 0 ((frag P u.1 u.2).map ParseSymbol.letter) ops=head++a::b::tail ∧
      a.level=v ∧ b.level=v ∧ a.symbol≠b.symbol) :
    ∃ (pi ti p q : ℕ) (x y : ParseSymbol), x≠y ∧ pi∈patternSplitNodes (PL v) alpha ∧
      pi∈layerRunEnds (PL v) ∧ ti∈layerRunEnds (TL v) ∧
      (PL v)[pi]?=some x ∧ (TL v)[ti]?=some x ∧
      (PL v)[pi+1]?=some y ∧ (TL v)[ti+1]?=some y ∧
      (fragmentSpelling ((PL v).take (pi+1))).length=p ∧
      (fragmentSpelling ((TL v).take (ti+1))).length=A.length+q ∧
      u.1 < p ∧ p < u.2 ∧ t.1 < q ∧ q < t.2 ∧ p-u.1=q-t.1 ∧
      ed (frag P 0 p) (frag X 0 q)+ed (frag P p P.length) (frag X q X.length)=ed P X := by
  obtain ⟨head,a,b,tail,shape,la,lb,diff⟩ := two
  let s := (frag P u.1 u.2).map ParseSymbol.letter
  have amem : a∈fragmentCover 0 s ops := by rw [shape]; simp
  have depth := ((monotone_fragment_levels s [] [] ops).2 0).1 a amem
  have reach : v ≤ ops.length := by have lim := depth_le s ops; omega
  have pGood := positive_layer PL ops v P pp p0 reach
  have tGood := positive_layer TL ops v (A++X++B) tp t0 reach
  have pSpan : (frag P u.1 u.2).length=u.2-u.1 := by simp [frag]; omega
  have xSpan : (frag X t.1 t.2).length=t.2-t.1 := by simp [frag]; omega
  have coincide : u.2-u.1=t.2-t.1 := by rw [←pSpan,←xSpan,copy]
  obtain ⟨text,works⟩ := context_insensitive_fragment_cover 0 s ops
  have ps : PL 0=(P.take u.1).map ParseSymbol.letter++s++(P.drop u.2).map ParseSymbol.letter := by
    rw [p0]
    simpa only [s,List.map_append] using congrArg (List.map ParseSymbol.letter) (letter_word P u.1 u.2 pu.le)
  have ts : TL 0=(A++X.take t.1).map ParseSymbol.letter++s++(X.drop t.2++B).map ParseSymbol.letter := by
    rw [t0]
    have raw : A++X++B=(A++X.take t.1)++frag X t.1 t.2++(X.drop t.2++B) := by
      simpa only [List.append_assoc] using congrArg (fun w : List ℕ => A++w++B) (letter_word X t.1 t.2 xt.le)
    simpa only [s,copy,List.map_append] using congrArg (List.map ParseSymbol.letter) raw
  have ph := (works _ _ _ pp ps).1
  have th := (works _ _ _ tp ts).1
  rw [shape,vletters,List.length_take_of_le (pu.le.trans pr)] at ph
  rw [shape,vletters,List.length_append,List.length_take_of_le (xt.le.trans xr)] at th
  obtain ⟨pi,px,py,pright⟩ := cover_pair PL v u.1 head tail a b pGood ph la lb
  obtain ⟨ti,tx,ty,tright⟩ := cover_pair TL v (A.length+t.1) head tail a b tGood th la lb
  have aPos : 0 < vol a.tokens := by
    have arity := (cover_location PL u.1 head (b::tail) a ph).1
    have az := pGood a.symbol (List.mem_iff_getElem?.mpr ⟨pi,px⟩)
    simpa only [FragmentPiece.tokens,vr] using Nat.mul_pos arity az
  have bPos : 0 < vol b.tokens := by
    have arity := (cover_location PL u.1 (head++[a]) tail b (by simpa only [List.append_assoc,List.singleton_append] using ph)).1
    have bz := pGood b.symbol (List.mem_iff_getElem?.mpr ⟨pi+1,py⟩)
    simpa only [FragmentPiece.tokens,vr] using Nat.mul_pos arity bz
  let delta := (coverSpelling head).length+vol a.tokens
  have ds : 0 < delta := by dsimp [delta]; omega
  have de : delta < u.2-u.1 := by
    have e := congrArg List.length text
    rw [shape,vletters,pSpan] at e
    simp only [coverSpelling,List.flatMap_append,List.flatMap_cons,List.length_append] at e
    change (coverSpelling head).length+(vol a.tokens+(vol b.tokens+(coverSpelling tail).length))=_ at e
    dsimp [delta]; omega
  have pin : pi < (PL v).length := (List.getElem?_eq_some_iff.mp px).choose
  have tin : ti < (TL v).length := (List.getElem?_eq_some_iff.mp tx).choose
  have pc : (PL v)[pi]?≠(PL v)[pi+1]? := by simpa only [px,py,ne_eq,Option.some.injEq] using diff
  have tc : (TL v)[ti]?≠(TL v)[ti+1]? := by simpa only [tx,ty,ne_eq,Option.some.injEq] using diff
  have split := cut (ilen u-delta) (by dsimp [ilen] at *; omega)
  rw [show u.2-(ilen u-delta)=u.1+delta by dsimp [ilen]; omega,
      show t.2-(ilen u-delta)=t.1+delta by dsimp [ilen]; omega] at split
  exact ⟨pi,ti,u.1+delta,t.1+delta,a.symbol,b.symbol,diff,
    (splits_spec _ _ _).mpr ⟨pin,pi,Or.inr ⟨pin,pc⟩,by omega,by omega⟩,
    (ends_spec _ _).mpr ⟨pin,pc⟩,(ends_spec _ _).mpr ⟨tin,tc⟩,px,tx,py,ty,
    by simpa only [delta,Nat.add_assoc] using pright,by simpa only [delta,Nat.add_assoc] using tright,
    by omega,by omega,by omega,by omega,by omega,split⟩
