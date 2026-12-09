-- Prove2me | solution 1 for DynApproxIdx.Main.nonuniform_hat_shift_or_nearby_defects
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-09T17:00:24.239592+00:00
-- url     : https://prove2.me/submissions/44ef9ec0-34ea-48b3-ada6-c26291b74b56

import Definitions.hex_57.hex_ef.Def_DynApproxIdx_Main_NearbyParseDefects
import Definitions.hex_4e.hex_7d.Def_DynApproxIdx_Main_SingleSymbolHat
import Theorems.hex_e9.hex_fb.Thm_DynApproxIdx_Main_distinct_dominating_symbols_split
import Theorems.hex_60.hex_8b.Thm_DynApproxIdx_Main_context_insensitive_fragment_cover
import Theorems.hex_4d.hex_fc.Thm_DynApproxIdx_Main_monotone_fragment_levels
import Theorems.hex_20.hex_61.Thm_DynApproxIdx_Main_shared_recompression_depth
import Theorems.hex_15.hex_2b.Thm_DynApproxIdx_Main_uniform_hat_shift_occurrence
import Theorems.hex_63.hex_e3.Thm_DynApproxIdx_Main_token_periodic_decomposition
import Theorems.hex_a3.hex_90.Thm_DynApproxIdx_Main_lemma_7_8

open DynApproxIdx.Main PMEdits.Main

namespace PreservedSingle
private abbrev W := List ParseSymbol
private abbrev Ix := ℕ × ℕ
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

private theorem positive_layer (L : ℕ → W) (ops : List FragmentPass) (v : ℕ) (p : List ℕ)
    (h : CompressionPath L 0 ops) (base : L 0=p.map ParseSymbol.letter) (reach : v ≤ ops.length) :
    positive (L v) := by
  have h0 : positive (L 0) := by
    intro x hx; rw [base] at hx
    obtain ⟨z,_,rfl⟩ := List.mem_map.mp hx
    exact Nat.zero_lt_succ 0
  simpa using layer_pos L 0 v ops h h0 reach

private theorem empty_half (s : W) : halfLevel ∅ s=s := by
  induction s using halfLevel.induct ∅ with
  | case1 => rfl
  | case2 _ => rfl
  | case3 _ _ _ hit _ => simp at hit
  | case4 x y xs _ ih => rw [halfLevel]; simp [ih]

private theorem pass_spelling (op : FragmentPass) (s : W) :
    fragmentSpelling (op.apply s)=fragmentSpelling s := by
  cases op with
  | runs =>
    have eq := (shared_recompression_depth [s] 0).1 ∅
    simpa [FragmentPass.apply,nextForest,empty_half] using eq
  | half L =>
    change fragmentSpelling (halfLevel L s)=_
    induction s using halfLevel.induct L with
    | case1 => rfl
    | case2 _ => rfl
    | case3 x y xs hit ih =>
      rw [halfLevel,if_pos hit]
      simpa [fragmentSpelling,ParseSymbol.spell,List.append_assoc] using congrArg (fun t => x.spell++(y.spell++t)) ih
    | case4 x y xs miss ih =>
      rw [halfLevel,if_neg miss]
      exact congrArg (x.spell++·) ih


private theorem owner_mono (s : W) {a b : ℕ} (h : a ≤ b) : fragmentOwner s a ≤ fragmentOwner s b := by
  induction s generalizing a b with
  | nil => rfl
  | cons x xs ih =>
    by_cases small : a<x.spell.length
    · simp [fragmentOwner,small]
    · have large : ¬b<x.spell.length := by omega
      simpa [fragmentOwner,small,large] using ih (Nat.sub_le_sub_right h x.spell.length)

private theorem owner_zero (s : W) (pos : positive s) : fragmentOwner s 0=0 := by
  cases s with
  | nil => rfl
  | cons x xs => simp only [fragmentOwner,if_pos (pos _ List.mem_cons_self)]

private theorem owner_unit (s : W) (pos : positive s) (a : ℕ) :
    fragmentOwner s (a+1) ≤ fragmentOwner s a+1 := by
  induction s generalizing a with
  | nil => exact Nat.zero_le _
  | cons x xs ih =>
    have rest : positive xs := fun y m => pos y (List.mem_cons_of_mem _ m)
    by_cases low : a<x.spell.length
    · by_cases inside : a+1<x.spell.length
      · simp [fragmentOwner,low,inside]
      · have endpos : a+1-x.spell.length=0 := by omega
        simp [fragmentOwner,low,inside,endpos,owner_zero xs rest]
    · have beyond : ¬a+1<x.spell.length := by omega
      have next : a+1-x.spell.length=(a-x.spell.length)+1 := by omega
      have step := ih rest (a-x.spell.length)
      simp only [fragmentOwner,if_neg low,if_neg beyond,next]
      omega

private theorem intermediate_owner (s : W) (pos : positive s) (a b k : ℕ) (ab : a ≤ b)
    (lo : fragmentOwner s a ≤ k) (hi : k ≤ fragmentOwner s b) :
    ∃ t, a ≤ t ∧ t ≤ b ∧ fragmentOwner s t=k := by
  induction b with
  | zero =>
    obtain rfl : a=0 := by omega
    exact ⟨0,le_rfl,le_rfl,le_antisymm lo hi⟩
  | succ b ih =>
    by_cases eq : a=b+1
    · exact ⟨a,le_rfl,ab,le_antisymm lo (eq.symm ▸ hi)⟩
    by_cases top : k ≤ fragmentOwner s b
    · obtain ⟨t,ta,tb,found⟩ := ih (by omega) top
      exact ⟨t,ta,by omega,found⟩
    · have jump := owner_unit s pos b
      exact ⟨b+1,ab,le_rfl,by omega⟩

private theorem path_spelling (L : ℕ → W) (lv n : ℕ) (ops : List FragmentPass)
    (path : CompressionPath L lv ops) (bound : n ≤ ops.length) :
    fragmentSpelling (L (lv+n))=fragmentSpelling (L lv) := by
  induction ops generalizing lv n with
  | nil =>
    obtain rfl : n=0 := by simpa using bound
    rfl
  | cons op ops ih =>
    cases n with
    | zero => rfl
    | succ n =>
      have later := ih (lv+1) n path.2 (by simpa using bound)
      have step : fragmentSpelling (L (lv+1))=fragmentSpelling (L lv) := by rw [path.1,pass_spelling]
      simpa only [Nat.succ_eq_add_one,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using later.trans step

private theorem last_owner (s : W) (pos : positive s) : fragmentOwner s (vol s-1)=s.length-1 := by
  induction s with
  | nil => rfl
  | cons x xs ih =>
    have sx := pos x (by simp)
    have tail : positive xs := fun y ymem => pos y (List.mem_cons_of_mem _ ymem)
    cases xs with
    | nil => simp only [vc,vn,Nat.add_zero,fragmentOwner,List.length_cons,List.length_nil]; rw [if_pos (by omega)]
    | cons y ys =>
      have sy := tail y (by simp)
      have vp : 0<vol (y::ys) := by simp only [vc]; omega
      have eq : vol (x::y::ys)-1-x.spell.length=vol (y::ys)-1 := by rw [vc]; omega
      have far : ¬vol (x::y::ys)-1<x.spell.length := by rw [vc]; omega
      rw [fragmentOwner,if_neg far,eq,ih tail]; simp; omega

private theorem hat_interval (s : W) (pos : positive s) (base n : ℕ) (non : 0<n) :
    fragmentHat s base n=Finset.Icc (fragmentOwner s base) (fragmentOwner s (base+(n-1))) := by
  ext i
  simp only [fragmentHat,Finset.mem_image,Finset.mem_range,Finset.mem_Icc]
  constructor
  · rintro ⟨d,hd,rfl⟩
    exact ⟨owner_mono s (by omega),owner_mono s (by omega)⟩
  · rintro ⟨lo,hi⟩
    obtain ⟨t,tlo,thi,eq⟩ := intermediate_owner s pos base (base+(n-1)) i (by omega) lo hi
    have rel : base+(t-base)=t := by omega
    exact ⟨t-base,by omega,by simpa only [rel] using eq⟩

private theorem extreme_gaps {s : W} (pos : positive s) (base n : ℕ) (non : 0<n)
    (M : Finset ℕ) {l r : ℕ} (low : fragmentOwner s base ≤ l) (high : r ≤ fragmentOwner s (base+(n-1)))
    (ord : l ≤ r) (between : ∀ i∈M, l ≤ i ∧ i ≤ r) :
    l-fragmentOwner s base ≤ ((fragmentHat s base n) \ M).card ∧
    fragmentOwner s (base+(n-1))-r ≤ ((fragmentHat s base n) \ M).card := by
  rw [hat_interval s pos base n non]
  let first:=fragmentOwner s base
  let last:=fragmentOwner s (base+(n-1))
  have L : Finset.Ico first l ⊆ Finset.Icc first last \ M := by
    intro j h
    obtain ⟨a,b⟩ := Finset.mem_Ico.mp h
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_Icc.mpr ⟨a,b.le.trans (ord.trans high)⟩,fun m => (Nat.not_le_of_lt b) (between j m).1⟩
  have R : Finset.Ioc r last ⊆ Finset.Icc first last \ M := by
    intro j h
    obtain ⟨a,b⟩ := Finset.mem_Ioc.mp h
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_Icc.mpr ⟨low.trans (ord.trans a.le),b⟩,fun m => (Nat.not_le_of_lt a) (between j m).2⟩
  exact ⟨by simpa [Nat.card_Ico] using Finset.card_le_card L,by simpa [Nat.card_Ioc] using Finset.card_le_card R⟩

private theorem right_band (s : W) (i radius : ℕ) (x : ParseSymbol) (hit : s[i]?=some x) (no : ¬NearRunEnd s i radius) :
    ∀ d ≤ radius+1, s[i+d]?=some x := by
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro bound
    cases d with
    | zero => simpa using hit
    | succ d =>
      have prev := ih d (by omega) (by omega)
      by_contra changed
      apply no
      have inside : i+d<s.length := (List.getElem?_eq_some_iff.mp prev).choose
      refine ⟨i+d,by omega,by omega,(ends_spec _ _).mpr ⟨inside,?_⟩,?_⟩
      · rw [prev]; intro e; apply changed; simpa only [Nat.add_assoc] using e.symm
      · intro t lo hi
        rw [hit]; have atT := ih (t-i) (by omega) (by omega)
        rwa [show i+(t-i)=t by omega] at atT

private theorem left_band (s : W) (i radius : ℕ) (x : ParseSymbol) (hit : s[i]?=some x) (no : ¬NearRunStart s i radius) :
    ∀ d ≤ radius+1, d ≤ i ∧ s[i-d]?=some x := by
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro bound
    cases d with
    | zero => simp [hit]
    | succ d =>
      obtain ⟨di,prev⟩ := ih d (by omega) (by omega)
      have span (z : ℕ) (lo : i-d ≤ z) (hi : z ≤ i) : s[z]?=s[i]? := by
        rw [hit]; have hh := (ih (i-z) (by omega) (by omega)).2
        rwa [show i-(i-z)=z by omega] at hh
      have neq : s[i-d]?≠none := by rw [prev]; exact Option.some_ne_none _
      have more : d+1 ≤ i := by
        by_contra! h
        exact no ⟨i-d,by omega,by omega,neq,Or.inl (by omega),span⟩
      refine ⟨more,?_⟩
      by_contra changed
      apply no
      refine ⟨i-d,by omega,by omega,neq,Or.inr ?_,span⟩
      rw [prev,show i-d-1=i-(d+1) by omega]
      exact changed

private theorem buffer (s : W) (i radius : ℕ) (x : ParseSymbol) (hit : s[i]?=some x)
    (no : ¬ RunBoundaryAnchor s i radius) (z : ℕ) (left : i ≤ z+(radius+1)) (right : z ≤ i+(radius+1)) : s[z]?=some x := by
  by_cases order : i ≤ z
  · have eq := right_band s i radius x hit (fun m => no (Or.inr m)) (z-i) (by omega)
    rwa [show i+(z-i)=z by omega] at eq
  · have eq := (left_band s i radius x hit (fun m => no (Or.inl m)) (i-z) (by omega)).2
    rwa [show i-(i-z)=z by omega] at eq

private theorem extremes (M : Finset Ix) (non : M.Nonempty) : ∃ a∈M, ∃ b∈M, ∀ z∈M, a.1 ≤ z.1 ∧ z.1 ≤ b.1 := by
  let keys:=M.image Prod.fst
  have live : keys.Nonempty := non.image _
  obtain ⟨a,ma,lo⟩ := Finset.mem_image.mp (Finset.min'_mem keys live)
  obtain ⟨b,mb,hi⟩ := Finset.mem_image.mp (Finset.max'_mem keys live)
  refine ⟨a,ma,b,mb,?_⟩
  intro z zm
  have m : z.1∈keys := Finset.mem_image.mpr ⟨z,zm,rfl⟩
  exact ⟨lo ▸ Finset.min'_le keys _ m,hi ▸ Finset.le_max' keys _ m⟩

private theorem owner_at (p b : W) (x : ParseSymbol) (t : ℕ) (low : vol p ≤ t)
    (high : t < vol p+x.spell.length) : fragmentOwner (p++x::b) t=p.length := by
  induction p generalizing t with
  | nil => simpa [fragmentOwner] using high
  | cons y ys ih =>
    simp only [vc] at low high
    rw [List.cons_append,fragmentOwner,if_neg (by omega)]
    rw [ih _ (by omega) (by omega)]
    simp [Nat.add_comm]

private theorem proper_interval (m k : ℕ) (I : List Ix) (f : ℕ → ℕ → ℕ) (v : ℕ)
    (part : IsBMRDOutput k m f I v) (hk : 0<k) (u : Ix) (mem : u∈I) : ilen u < m := by
  have total := part.1.2.length_eq
  change (I.flatMap _).length=(List.range m).length at total
  have eq : (I.map ilen).sum=m := by
    change (I.map (fun x : Ix => x.2-x.1)).sum=m
    simpa using total
  obtain ⟨pre,tail,shape⟩ := List.mem_iff_append.mp mem
  have bound := part.2.1
  rw [shape] at eq bound
  simp only [List.map_append,List.map_cons,List.sum_append,List.sum_cons,List.length_append,List.length_cons] at eq bound
  have rest : pre++tail≠[] := by intro nil; obtain ⟨p,t⟩ := List.append_eq_nil_iff.mp nil; simp [p,t] at bound; omega
  obtain ⟨z,zs,zshape⟩ := List.exists_cons_of_ne_nil rest
  have zm : z∈pre++tail := by rw [zshape]; simp
  have inz : z∈I := by
    rw [shape]
    exact (List.mem_append.mp zm).elim (fun h => List.mem_append_left (u::tail) h) (fun h => List.mem_append_right pre (List.mem_cons_of_mem u h))
  have zp := (part.1.1 z inz).1
  have less : 0 < ilen z := by unfold ilen; omega
  have rest_sum : (pre.map ilen).sum+(tail.map ilen).sum=(ilen z)+(zs.map ilen).sum := by
    change _ = ((z::zs).map ilen).sum
    rw [←zshape,List.map_append,List.sum_append]
  omega

private theorem in_offset (v : ℕ) (pre post : List FragmentPiece) (c : FragmentPiece) (lev : c.level=v)
    (alive : 0<vol c.tokens) : (coverSpelling pre).length∈dominatingOffsets v (pre++c::post) := by
  induction pre with
  | nil =>
    change 0∈dominatingOffsets v (c::post)
    rw [dominatingOffsets,if_pos lev]
    exact Finset.mem_union_left _ (Finset.mem_range.mpr alive)
  | cons p ps ih =>
    apply Finset.mem_union_right
    exact Finset.mem_image.mpr ⟨_,ih,by simp [coverSpelling]⟩

private theorem tied_symbol (P : List ℕ) (v : ℕ) (ops : List FragmentPass) (PL : ℕ → W)
    (p0 : PL 0=P.map ParseSymbol.letter) (pp : CompressionPath PL 0 ops) (positiveW : positive (PL v))
    (J T : List Ix) (u : Ix) (inJ : u∈J) (low : u.1<u.2) (high : u.2 ≤ P.length) (proper : ilen u<P.length)
    (top : patternLevelOracle P ops u.1 u.2=v) :
    ∃ z∈alignedStiffenerMarks P ops v J T, ∃ sym : ParseSymbol,
      (PL v)[fragmentOwner (PL v) z.1]?=some sym ∧ 0<sym.spell.length ∧ sym.spell.length<P.length := by
  let s := (frag P u.1 u.2).map ParseSymbol.letter
  have slen : s.length=ilen u := by simp [s,frag,ilen]; omega
  have level : fragmentLevel s ops=v := by simpa [s,patternLevelOracle,layerSlice,frag] using top
  have ne : s≠[] := by intro nil; rw [nil,List.length_nil] at slen; unfold ilen at slen; omega
  obtain ⟨c,cm,cv⟩ := ((monotone_fragment_levels s [] [] ops).2 0).2 ne
  have atV : c.level=v := by simpa only [level,Nat.zero_add] using cv
  obtain ⟨pre,tail,shape⟩ := List.mem_iff_append.mp cm
  obtain ⟨spell,valid⟩ := context_insensitive_fragment_cover 0 s ops
  have raw : PL 0=(P.take u.1).map ParseSymbol.letter++s++(P.drop u.2).map ParseSymbol.letter := by
    rw [p0]; simpa only [s,List.map_append] using congrArg (List.map ParseSymbol.letter) (letter_word P u.1 u.2 low.le)
  have loc := (valid PL _ _ pp raw).1
  rw [vletters,List.length_take_of_le (low.le.trans high),shape] at loc
  obtain ⟨ar,a,b,ap,off⟩ := cover_location PL u.1 pre tail c loc
  rw [atV] at ap
  change vol a=u.1+(coverSpelling pre).length at off
  obtain ⟨n,en⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt ar)
  have row : PL v=a++c.symbol::(List.replicate n c.symbol++b) := by simpa only [FragmentPiece.tokens,en,List.replicate_succ,List.append_assoc,List.cons_append] using ap
  have good : 0<c.symbol.spell.length := positiveW _ (by rw [row];simp)
  have birth : c.symbol.spell.length ≤ vol c.tokens := by simp only [FragmentPiece.tokens,vr,en,Nat.succ_mul];omega
  let d:=(coverSpelling pre).length
  have hd : d∈blockDominatingOffsets P ops v u := by
    change _∈dominatingOffsets v _
    have st : layerSlice (P.map ParseSymbol.letter) u.1 u.2=s := by simp [s,layerSlice,frag]
    rw [st,shape]
    exact in_offset v pre tail c atV (good.trans_le birth)
  obtain ⟨i,hi,eq⟩ := List.mem_iff_getElem.mp inJ
  have get : J.getD i (0,0)=u := (List.getD_eq_getElem _ _ hi).trans eq
  let z : Ix := (u.1+d,(T.getD i (0,0)).1+d)
  have marked : z∈alignedStiffenerMarks P ops v J T := by
    apply Finset.mem_biUnion.mpr
    refine ⟨i,Finset.mem_range.mpr hi,?_⟩
    change z∈(blockDominatingOffsets _ _ _ (J.getD i (0,0))).image _
    rw [get]; exact Finset.mem_image.mpr ⟨d,hd,rfl⟩
  refine ⟨z,marked,c.symbol,?_,good,?_⟩
  · change (PL v)[fragmentOwner (PL v) (u.1+d)]?=_
    rw [row,owner_at a _ c.symbol _ (by omega) (by omega)]
    simp
  · have eq := congrArg List.length spell
    rw [shape] at eq
    have spellSize : vol s=ilen u := by change (fragmentSpelling _).length=_; rw [vletters]; simpa [s] using slen
    change (coverSpelling (pre++c::tail)).length=vol s at eq
    rw [spellSize] at eq
    simp only [coverSpelling,List.flatMap_append,List.flatMap_cons,List.length_append] at eq
    change _+(vol c.tokens+_)=ilen u at eq
    omega

private theorem larger_candidate {s : W} {i a b : ℕ} (h : i∈patternSplitNodes s a) (ab : a ≤ b) : i∈patternSplitNodes s b := by
  obtain ⟨bound,e,edge,left,right⟩ := (splits_spec _ _ _).mp h
  exact (splits_spec _ _ _).mpr ⟨bound,e,edge,by omega,by omega⟩

private theorem larger_end {s : W} {i a b : ℕ} (h : NearRunEnd s i a) (ab : a ≤ b) : NearRunEnd s i b := by
  obtain ⟨e,low,hi,mem,same⟩ := h
  exact ⟨e,low,by omega,mem,same⟩

private theorem single_certs (P X A B : List ℕ) (k v alpha : ℕ) (I : List (ℕ × ℕ)) (ops : List FragmentPass)
    (PL TL : ℕ → List ParseSymbol) (part : IsBMRDOutput k P.length (patternLevelOracle P ops) I v) (hk : 0<k)
    (cost : ed P X ≤ k) (pp : CompressionPath PL 0 ops) (tp : CompressionPath TL 0 ops)
    (p0 : PL 0=P.map ParseSymbol.letter) (t0 : TL 0=(A++X++B).map ParseSymbol.letter)
    (pf : (PL ops.length).length ≤ 1) (tf : (TL ops.length).length ≤ 1)
    (radius : (I.length+ed P X)*(2*ops.length+1)+ed P X < alpha) :
    ∃ J T : List (ℕ × ℕ), J.length=T.length ∧ IsSortedDisjoint J ∧ IsSortedDisjoint T ∧
      (∀ j∈J, j.2 ≤ P.length) ∧ (∀ t∈T, t.2 ≤ X.length) ∧ J.length ≤ I.length+ed P X ∧
      (∀ (i : ℕ) (h : i<J.length) (h' : i<T.length), frag P J[i].1 J[i].2=frag X T[i].1 T[i].2) ∧
      let PS := alignedDominants P ops (PL v) v 0 J
      let TS := alignedDominants X ops (TL v) v A.length T
      OrderedDominatingMarks P X A (PL v) (TL v) PS TS (alignedStiffenerMarks P ops v J T) ((I.length+ed P X)*(2*ops.length+1)+ed P X) ∧
      PS.Nonempty ∧ TS.Nonempty ∧
      (StiffenerRunSplit P X A (PL v) (TL v) PS TS alpha ∨
        ∃ x : ParseSymbol, 0<x.spell.length ∧ x.spell.length<P.length ∧
          (∀ i∈PS, (PL v)[i]?=some x) ∧ (∀ i∈TS, (TL v)[i]?=some x) ∧
          SingleSymbolHatEnds (TL v) A.length X.length alpha x) := by
  obtain ⟨J,T,len,sj,st,jv,tv,vBound,⟨u,um,ui,ulev⟩,count,align,pImg,tImg,sound,sorted,pCap,tCap,distinctCase⟩ :=
    distinct_dominating_symbols_split P X A B k v I ops PL TL part cost pp tp p0 t0 pf tf
  let M := alignedStiffenerMarks P ops v J T
  let pi := fun z : Ix => fragmentOwner (PL v) z.1
  let ti := fun z : Ix => fragmentOwner (TL v) (A.length+z.2)
  let PS := alignedDominants P ops (PL v) v 0 J
  let TS := alignedDominants X ops (TL v) v A.length T
  let beta := (I.length+ed P X)*(2*ops.length+1)+ed P X
  change PS=M.image pi at pImg
  change TS=M.image ti at tImg
  have ppos := positive_layer PL ops v P pp p0 vBound
  have tpos := positive_layer TL ops v (A++X++B) tp t0 vBound
  obtain ⟨z,zm,x,seed,good,short⟩ := tied_symbol P v ops PL p0 pp ppos J T u um (sj.1 _ um) (jv _ um) (proper_interval _ _ _ _ _ part hk u ui) ulev
  have pIn (z : Ix) (m : z∈M) : pi z∈PS := pImg ▸ Finset.mem_image.mpr ⟨z,m,rfl⟩
  have tIn (z : Ix) (m : z∈M) : ti z∈TS := tImg ▸ Finset.mem_image.mpr ⟨z,m,rfl⟩
  refine ⟨J,T,len,sj,st,jv,tv,count,align,⟨⟨z,zm⟩,pImg,tImg,sound,sorted,pCap,tCap⟩,⟨_,pIn z zm⟩,⟨_,tIn z zm⟩,?_⟩
  by_cases answer : StiffenerRunSplit P X A (PL v) (TL v) PS TS alpha
  · exact Or.inl answer
  right
  have puniform (i : ℕ) (im : i∈PS) : (PL v)[i]?=some x := by
    by_contra miss
    have different : (PL v)[i]?≠(PL v)[pi z]? := fun h => miss (h.trans seed)
    obtain ⟨p,t,a,b,s,pm,tm,inc,_pr,tr,ph,th,pEnd,tEnd,ap,ac,bp,bc,cut⟩ := distinctCase ⟨i,im,pi z,pIn z zm,different⟩
    exact answer ⟨p,t,a,b,s,pm,tm,larger_candidate inc radius.le,Or.inr (larger_end tr radius.le),ph,th,pEnd,tEnd,ap,ac,bp,bc,cut⟩
  have tuniform (i : ℕ) (im : i∈TS) : (TL v)[i]?=some x := by
    rw [tImg] at im
    obtain ⟨n,nm,rfl⟩ := Finset.mem_image.mp im
    obtain ⟨y,_,_,_,_,_,_,py,ty,_,_,_⟩ := sound n nm
    have eq : some y=some x := py.symm.trans (puniform _ (pIn n nm))
    exact ty.trans eq
  refine ⟨x,good,short,puniform,tuniform,?_⟩
  obtain ⟨a,ma,b,mb,edges⟩ := extremes M ⟨z,zm⟩
  have prange (i : ℕ) (m : i∈PS) : pi a ≤ i ∧ i ≤ pi b := by
    rw [pImg] at m
    obtain ⟨n,nm,rfl⟩ := Finset.mem_image.mp m
    exact ⟨owner_mono _ (edges n nm).1,owner_mono _ (edges n nm).2⟩
  have trange (i : ℕ) (m : i∈TS) : ti a ≤ i ∧ i ≤ ti b := by
    rw [tImg] at m
    obtain ⟨n,nm,rfl⟩ := Finset.mem_image.mp m
    exact ⟨owner_mono _ (Nat.add_le_add_left (sorted a ma n nm (edges n nm).1) _),
      owner_mono _ (Nat.add_le_add_left (sorted n nm b mb (edges n nm).2) _)⟩
  obtain ⟨_,p,q,aup,apm,auq,aqm,_,_,_,_,_⟩ := sound a ma
  obtain ⟨_,p',q',bup,bpm,buq,bqm,_,_,_,_,_⟩ := sound b mb
  have posP : 0<P.length := by omega
  have posX : 0<X.length := by omega
  have nearP := extreme_gaps ppos 0 P.length posP PS (l:=pi a) (r:=pi b)
    (by simpa only [Nat.zero_add] using owner_mono (PL v) (show 0 ≤ a.1 by omega))
    (by simpa only [Nat.zero_add] using owner_mono (PL v) (show b.1 ≤ P.length-1 by omega))
    (prange _ (pIn a ma)).2 prange
  have nearT := extreme_gaps tpos A.length X.length posX TS (l:=ti a) (r:=ti b)
    (owner_mono _ (by omega : A.length ≤ A.length+a.2))
    (owner_mono _ (by omega : A.length+b.2 ≤ A.length+(X.length-1))) (trange _ (tIn a ma)).2 trange
  have plen : vol (PL v)=P.length := by
    have eq := congrArg List.length (path_spelling PL 0 v ops pp vBound)
    simpa only [Nat.zero_add,p0,vletters] using eq
  have pend : fragmentOwner (PL v) (0+(P.length-1))=(PL v).length-1 := by rw [Nat.zero_add,←plen,last_owner _ ppos]
  rw [owner_zero _ ppos,Nat.sub_zero,pend] at nearP
  have aidx : pi a<(PL v).length := (List.getElem?_eq_some_iff.mp (puniform _ (pIn a ma))).choose
  have bidx : pi b<(PL v).length := (List.getElem?_eq_some_iff.mp (puniform _ (pIn b mb))).choose
  have pca : pi a∈patternSplitNodes (PL v) alpha :=
    (splits_spec _ _ _).mpr ⟨aidx,0,Or.inl rfl,by omega,by have h:=nearP.1.trans pCap; omega⟩
  have pcb : pi b∈patternSplitNodes (PL v) alpha := by
    let n:=(PL v).length-1
    have inside : n<(PL v).length := by dsimp [n]; omega
    have next : (PL v)[n+1]?=none := List.getElem?_eq_none_iff.mpr (by dsimp [n]; omega)
    have edge : (PL v)[n]?≠(PL v)[n+1]? := by rw [next,List.getElem?_eq_getElem inside]; exact Option.some_ne_none _
    have gap := nearP.2.trans pCap
    exact (splits_spec _ _ _).mpr ⟨bidx,n,Or.inr ⟨inside,edge⟩,by dsimp [n]; omega,by dsimp [n];omega⟩
  have no_anchor (z : Ix) (m : z∈M) (cand : pi z∈patternSplitNodes (PL v) alpha) : ¬ RunBoundaryAnchor (TL v) (ti z) alpha := by
    intro anchor
    obtain ⟨sym,p,q,up,hp,uq,hq,ps,ts,pe,te,cut⟩ := sound z m
    exact answer ⟨pi z,ti z,p,q,sym,pIn z m,tIn z m,cand,anchor,ps,ts,pe,te,by omega,hp,by omega,hq,cut⟩
  let L:=fragmentOwner (TL v) A.length
  let R:=fragmentOwner (TL v) (A.length+(X.length-1))
  have gL : ti a-L < alpha := lt_of_le_of_lt (nearT.1.trans tCap) radius
  have gR : R-ti b < alpha := lt_of_le_of_lt (nearT.2.trans tCap) radius
  have lo : L ≤ ti a := owner_mono _ (by omega : A.length ≤ A.length+a.2)
  have hi : ti b ≤ R := owner_mono _ (by omega : A.length+b.2 ≤ A.length+(X.length-1))
  have lr : L ≤ R := owner_mono _ (by omega : A.length ≤ A.length+(X.length-1))
  have left := buffer (TL v) (ti a) alpha x (tuniform _ (tIn a ma)) (no_anchor a ma pca)
  have right := buffer (TL v) (ti b) alpha x (tuniform _ (tIn b mb)) (no_anchor b mb pcb)
  change (TL v)[R+1]?=some x ∧ ((∀ i, L ≤ i → i ≤ R → (TL v)[i]?=some x) ∨ _)
  refine ⟨right (R+1) (by omega) (by omega),?_⟩
  by_cases long : alpha ≤ R-L+1
  · right
    refine ⟨long,?_⟩
    intro j jlt
    exact ⟨left (L+j) (by omega) (by omega),right (R-j) (by omega) (by omega)⟩
  · left
    intro i li ir
    exact left i (by omega) (by omega)

end PreservedSingle

open DynApproxIdx.Main PMEdits.Main

private abbrev W := List ParseSymbol
private abbrev vol (s : W) := (fragmentSpelling s).length
@[local simp] private theorem vc (x : ParseSymbol) (s : W) : vol (x::s)=x.spell.length+vol s := by simp [vol,fragmentSpelling]
@[local simp] private theorem va (a b : W) : vol (a++b)=vol a+vol b := by simp [vol,fragmentSpelling]
@[local simp] private theorem vn : vol []=0 := rfl
@[local simp] private theorem vr (x : ParseSymbol) (n : ℕ) : vol (List.replicate n x)=n*x.spell.length := by simp [vol,fragmentSpelling]

private theorem empty_half (s : W) : halfLevel ∅ s=s := by
  induction s using halfLevel.induct ∅ with
  | case1 => rfl
  | case2 _ => rfl
  | case3 _ _ _ hit _ => simp at hit
  | case4 x y xs _ ih => rw [halfLevel]; simp [ih]

private theorem pass_spelling (op : FragmentPass) (s : W) :
    fragmentSpelling (op.apply s)=fragmentSpelling s := by
  cases op with
  | runs =>
    have eq := (shared_recompression_depth [s] 0).1 ∅
    simpa [FragmentPass.apply,nextForest,empty_half] using eq
  | half L =>
    change fragmentSpelling (halfLevel L s)=_
    induction s using halfLevel.induct L with
    | case1 => rfl
    | case2 _ => rfl
    | case3 x y xs hit ih =>
      rw [halfLevel,if_pos hit]
      simpa [fragmentSpelling,ParseSymbol.spell,List.append_assoc] using congrArg (fun t => x.spell++(y.spell++t)) ih
    | case4 x y xs miss ih =>
      rw [halfLevel,if_neg miss]
      exact congrArg (x.spell++·) ih


private theorem owner_mono (s : W) {a b : ℕ} (h : a ≤ b) : fragmentOwner s a ≤ fragmentOwner s b := by
  induction s generalizing a b with
  | nil => rfl
  | cons x xs ih =>
    by_cases small : a<x.spell.length
    · simp [fragmentOwner,small]
    · have large : ¬b<x.spell.length := by omega
      simpa [fragmentOwner,small,large] using ih (Nat.sub_le_sub_right h x.spell.length)

private theorem path_spelling (L : ℕ → W) (lv n : ℕ) (ops : List FragmentPass)
    (path : CompressionPath L lv ops) (bound : n ≤ ops.length) :
    fragmentSpelling (L (lv+n))=fragmentSpelling (L lv) := by
  induction ops generalizing lv n with
  | nil =>
    obtain rfl : n=0 := by simpa using bound
    rfl
  | cons op ops ih =>
    cases n with
    | zero => rfl
    | succ n =>
      have later := ih (lv+1) n path.2 (by simpa using bound)
      have step : fragmentSpelling (L (lv+1))=fragmentSpelling (L lv) := by rw [path.1,pass_spelling]
      simpa only [Nat.succ_eq_add_one,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using later.trans step

private theorem raw_bounds (w : W) (p : ℕ) (valid : p<vol w) :
    vol (w.take (fragmentOwner w p)) ≤ p ∧ p < vol (w.take (fragmentOwner w p+1)) := by
  induction w generalizing p with
  | nil => simp at valid
  | cons x xs ih =>
    by_cases first : p<x.spell.length
    · simp [fragmentOwner,first]
    · have h : p-x.spell.length<vol xs := by rw [vc] at valid; omega
      have bounds := ih _ h
      rw [fragmentOwner,if_neg first]
      have form (i : ℕ) : (x::xs).take (1+i)=x::xs.take i := by rw [Nat.add_comm]; rfl
      rw [form,Nat.add_assoc,form,vc,vc]
      omega

private theorem cut_word {α : Type} (p w b : List α) (l n : ℕ) (h : l+n ≤ w.length) :
    ((p++w++b).drop (p.length+l)).take n=(w.drop l).take n := by
  rw [List.append_assoc,←List.drop_drop,List.drop_left,List.drop_append_of_le_length (by omega : l ≤ w.length)]
  exact List.take_append_of_le_length (by simp [List.length_drop]; omega)

private theorem repeated_window (pre Q post : List ℕ) (n i m : ℕ)
    (cap : i+m ≤ (List.replicate n Q).flatten.length) :
    let T:=pre++(List.replicate (n+1) Q).flatten++post
    frag T (pre.length+i+Q.length) (pre.length+i+m+Q.length)=frag T (pre.length+i) (pre.length+i+m) := by
  let center:=(List.replicate n Q).flatten
  let T:=pre++(List.replicate (n+1) Q).flatten++post
  have front : T=pre++center++(Q++post) := by simp [T,center,List.replicate_succ',List.append_assoc]
  have after : T=(pre++Q)++center++post := by simp [T,center,List.replicate_succ,List.append_assoc]
  change frag T _ _=frag T _ _
  conv_lhs => rw [after]
  conv_rhs => rw [front]
  have gap1 : pre.length+i+m+Q.length-(pre.length+i+Q.length)=m := by omega
  have gap0 : pre.length+i+m-(pre.length+i)=m := by omega
  have start : pre.length+i+Q.length=(pre++Q).length+i := by simp; omega
  rw [frag,frag,gap1,gap0,start,cut_word _ _ _ _ _ cap,cut_word _ _ _ _ _ cap]

private theorem tokens_uniform (w : W) (l len : ℕ) (x : ParseSymbol) (endpos : l+len ≤ w.length)
    (all : ∀ i, l ≤ i → i<l+len → w[i]?=some x) :
    (w.drop l).take len=List.replicate len x := by
  apply List.ext_getElem (by simp; omega)
  intro j hj _
  have ix : l+j<w.length := by simp at hj;omega
  have tag := all (l+j) (by omega) (by simp at hj;omega)
  simpa only [List.getElem_take,List.getElem_drop,List.getElem_replicate] using (List.getElem?_eq_some_iff.mp tag).choose_spec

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

private theorem positive_layer (L : ℕ → W) (ops : List FragmentPass) (v : ℕ) (p : List ℕ)
    (h : CompressionPath L 0 ops) (base : L 0=p.map ParseSymbol.letter) (reach : v ≤ ops.length) :
    positive (L v) := by
  have h0 : positive (L 0) := by
    intro x hx; rw [base] at hx
    obtain ⟨z,_,rfl⟩ := List.mem_map.mp hx
    exact Nat.zero_lt_succ 0
  simpa using layer_pos L 0 v ops h h0 reach

private theorem tag_at (w : W) (l : ℕ) (x : ParseSymbol) (hit : w[l]?=some x) :
    w.take (l+1)=w.take l++[x] := by simp [List.take_add_one,hit]

private theorem mixed_geometry (w : W) (A X B : List ℕ) (x : ParseSymbol) (alpha : ℕ) (large : 1<alpha)
    (spell : fragmentSpelling w=A++X++B)
    (next : w[fragmentOwner w (A.length+(X.length-1))+1]?=some x)
    (mixed : ∃ i, fragmentOwner w A.length ≤ i ∧ i ≤ fragmentOwner w (A.length+(X.length-1)) ∧ w[i]?≠some x)
    (ends : ∀ j<alpha, w[fragmentOwner w A.length+j]?=some x ∧ w[fragmentOwner w (A.length+(X.length-1))-j]?=some x) :
    ∃ (front core back : W) (d t : ℕ),
      w=front++x::(core++x::x::back) ∧ A.length=vol front+d ∧ d<x.spell.length ∧ 0<t ∧ t ≤ x.spell.length ∧
      X=x.spell.drop d++fragmentSpelling core++x.spell.take t ∧
      A.length+X.length=vol front+x.spell.length+vol core+t ∧
      (∃ (r : ℕ) (y : ParseSymbol) (s : W), alpha-1 ≤ r ∧ y≠x ∧ core=List.replicate r x++y::s) ∧
      (∃ (r : ℕ) (y : ParseSymbol) (s : W), alpha-1 ≤ r ∧ y≠x ∧ core=s++y::List.replicate r x) := by
  let l:=fragmentOwner w A.length
  let r:=fragmentOwner w (A.length+(X.length-1))
  obtain ⟨i,il,ir,miss⟩ := mixed
  change l ≤ i at il
  change i ≤ r at ir
  have tags := ends 0 (by omega)
  change w[l+0]?=some x ∧ w[r-0]?=some x at tags
  simp only [Nat.add_zero,Nat.sub_zero] at tags
  have before : l < i := by
    by_contra h
    have e : l=i := by omega
    exact miss (e ▸ tags.1)
  have after : i < r := by
    by_contra h
    have e : r=i := by omega
    exact miss (e ▸ tags.2)
  have positiveX : 0<X.length := by
    by_contra h
    have e : X.length=0 := by omega
    have eq : r=l := by simp [r,l,e]
    omega
  have room : A.length+X.length ≤ vol w := by simp [vol,spell]
  have lb := raw_bounds w A.length (by omega)
  have rb := raw_bounds w (A.length+(X.length-1)) (by omega)
  change vol (w.take l) ≤ A.length ∧ A.length<vol (w.take (l+1)) at lb
  change vol (w.take r) ≤ A.length+(X.length-1) ∧ A.length+(X.length-1)<vol (w.take (r+1)) at rb
  let front:=w.take l
  let core:=(w.drop (l+1)).take (r-(l+1))
  let back:=w.drop (r+2)
  let d:=A.length-vol front
  let t:=A.length+X.length-vol (w.take r)
  have rin : r+1<w.length := (List.getElem?_eq_some_iff.mp next).choose
  have lo : l+1+(r-(l+1))=r := by omega
  have preshape : w.take r=front++x::core := by
    have h := List.take_add (l:=w) (i:=l+1) (j:=r-(l+1))
    rw [lo,tag_at _ _ _ tags.1] at h
    simpa [front,core,List.append_assoc] using h
  have more := tag_at w r x tags.2
  have extra := tag_at w (r+1) x next
  have shape : w=front++x::(core++x::x::back) := by
    calc
      w = w.take (r+2)++back := (List.take_append_drop _ _).symm
      _ = _ := by rw [extra,more,preshape]; simp [List.append_assoc]
  have pshape : vol (w.take r)=vol front+x.spell.length+vol core := by rw [preshape]; simp; omega
  have pplus : vol (w.take (r+1))=vol (w.take r)+x.spell.length := by rw [more]; simp
  have lplus : vol (w.take (l+1))=vol front+x.spell.length := by rw [tag_at _ _ _ tags.1]; simp [front]
  change vol front ≤ A.length ∧ _ at lb
  have doff : A.length=vol front+d := by dsimp [d];omega
  have dsmall : d<x.spell.length := by omega
  have toff : A.length+X.length=vol front+x.spell.length+vol core+t := by dsimp [t];omega
  have tpos : 0<t := by omega
  have tsmall : t ≤ x.spell.length := by omega
  have words : A++X++B=fragmentSpelling front++(x.spell++(fragmentSpelling core++(x.spell++(x.spell++fragmentSpelling back)))) := by
    rw [←spell]; conv_lhs => rw [shape]
    simp [fragmentSpelling]
  let preword := fragmentSpelling front++x.spell.take d
  let center := x.spell.drop d++fragmentSpelling core++x.spell.take t
  let suffix := x.spell.drop t++x.spell++fragmentSpelling back
  have plen : preword.length=A.length := by simp [preword,List.length_take,vol] at *;omega
  have clen : center.length=X.length := by
    change (x.spell.drop d++fragmentSpelling core++x.spell.take t).length=_
    simp only [List.length_append,List.length_drop,List.length_take,Nat.min_eq_left tsmall]
    change _+vol core+_=_
    omega
  have full : A++X++B=preword++center++suffix := by
    rw [words]; dsimp [preword,center,suffix]
    simp only [List.append_assoc]
    rw [←List.append_assoc (x.spell.take d),List.take_append_drop,
      ←List.append_assoc (x.spell.take t),List.take_append_drop]
  have actual : X=center := by
    have eq := congrArg (fun w : List ℕ => (w.drop A.length).take X.length) full
    change ((A++X++B).drop A.length).take X.length=((preword++center++suffix).drop A.length).take X.length at eq
    conv_lhs at eq => rw [List.append_assoc,List.drop_left,List.take_left]
    conv_rhs at eq => rw [←plen,←clen,List.append_assoc,List.drop_left,List.take_left]
    exact eq
  have corelen : core.length=r-(l+1) := by simp [core];omega
  have itag (j : ℕ) (hj : j<core.length) : core[j]?=w[l+1+j]? := by
    have jj : j<r-(l+1) := corelen ▸ hj
    rw [show core=(w.drop (l+1)).take (r-(l+1)) by rfl,List.getElem?_take_of_lt jj,List.getElem?_drop]
  let idx:=i-(l+1)
  have idxok : idx<core.length := by dsimp [idx];omega
  have mb : core[idx]≠x := by
    intro eq; apply miss
    have ih := itag idx idxok
    rw [List.getElem?_eq_getElem idxok,eq] at ih
    simpa [idx,show l+1+(i-(l+1))=i by omega] using ih.symm
  have exists_bad : ∃ z∈core,z≠x := ⟨_,List.getElem_mem idxok,mb⟩
  have find_first (s : W) (bad : ∃ z∈s,z≠x) : ∃ (n : ℕ) (y : ParseSymbol) (tail : W), y≠x ∧ s=List.replicate n x++y::tail := by
    induction s with
    | nil => simp at bad
    | cons h tail ih =>
      by_cases hx : h=x
      · obtain ⟨z,mem,ne⟩ := bad
        obtain ⟨n,y,rest,neq,form⟩ := ih ⟨z,(List.mem_cons.mp mem).resolve_left (by rintro rfl; exact ne hx),ne⟩
        exact ⟨n+1,y,rest,neq,by rw [hx,form,List.replicate_succ,List.cons_append]⟩
      · exact ⟨0,h,tail,hx,rfl⟩
  obtain ⟨p,y,ys,ybad,pform⟩ := find_first core exists_bad
  have ptag : core[p]?=some y := by rw [pform]; simp
  have pok : p<core.length := (List.getElem?_eq_some_iff.mp ptag).choose
  have enoughp : alpha-1 ≤ p := by
    by_contra h
    have same := (ends (p+1) (by omega)).1
    change w[l+(p+1)]?=some x at same
    have pt := (itag p pok).symm.trans ptag
    rw [show l+1+p=l+(p+1) by omega,same] at pt
    exact ybad (Option.some.inj pt.symm)
  obtain ⟨q,z,zs,zbad,qform⟩ := find_first core.reverse (by simpa using exists_bad)
  have last : core=zs.reverse++z::List.replicate q x := by
    have eq := congrArg List.reverse qform
    simpa [List.reverse_append,List.reverse_replicate,List.append_assoc] using eq
  have qtag : core[zs.length]?=some z := by rw [last,show zs.length=zs.reverse.length by simp];simp
  have qok : zs.length<core.length := (List.getElem?_eq_some_iff.mp qtag).choose
  have tail_len := congrArg List.length last
  simp only [List.length_append,List.length_reverse,List.length_cons,List.length_replicate] at tail_len
  have enoughq : alpha-1 ≤ q := by
    by_contra h
    have same := (ends (q+1) (by omega)).2
    change w[r-(q+1)]?=some x at same
    have pt := (itag _ qok).symm.trans qtag
    rw [show l+1+zs.length=r-(q+1) by omega,same] at pt
    exact zbad (Option.some.inj pt.symm)
  exact ⟨front,core,back,d,t,shape,doff,dsmall,tpos,tsmall,actual,toff,⟨p,y,ys,enoughp,ybad,pform⟩,⟨q,z,zs.reverse,enoughq,zbad,last⟩⟩
private theorem uniform_shift (w : W) (a n : ℕ) (x : ParseSymbol) (nn : 0<n) (limit : a+n ≤ vol w)
    (all : ∀ i, fragmentOwner w a ≤ i → i ≤ fragmentOwner w (a+(n-1)) → w[i]?=some x)
    (after : w[fragmentOwner w (a+(n-1))+1]?=some x) :
    a+n+x.spell.length ≤ vol w ∧
    frag (fragmentSpelling w) (a+x.spell.length) (a+n+x.spell.length)=frag (fragmentSpelling w) a (a+n) := by
  let l:=fragmentOwner w a
  let r:=fragmentOwner w (a+(n-1))
  let times:=r-l+1
  have lr : l ≤ r := owner_mono _ (by omega : a ≤ a+(n-1))
  have rin : r+1<w.length := (List.getElem?_eq_some_iff.mp after).choose
  have atRight : l+times=r+1 := by omega
  have cap : l+(times+1) ≤ w.length := by omega
  have each (i : ℕ) (low : l ≤ i) (hi : i<l+(times+1)) : w[i]?=some x := by
    by_cases n : i=r+1
    · exact n ▸ after
    · exact all _ low (by omega)
  have run := tokens_uniform w l (times+1) x cap each
  have run0 := tokens_uniform w l times x (by omega) (fun i low hi => all i low (by omega))
  let head:=w.take l
  let tail:=w.drop (l+(times+1))
  let preWord:=fragmentSpelling head
  let suffix:=fragmentSpelling tail
  have shape : w=head++List.replicate (times+1) x++tail := by
    change w=w.take l++List.replicate (times+1) x++w.drop (l+(times+1))
    rw [←run,←List.take_add,List.take_append_drop]
  have prefix_end : w.take (r+1)=head++List.replicate times x := by rw [←atRight,List.take_add,run0]
  have left := (raw_bounds w a (by omega)).1
  have right := (raw_bounds w (a+(n-1)) (by omega)).2
  change vol head ≤ a at left
  change a+(n-1)<vol (w.take (r+1)) at right
  rw [prefix_end,va,vr] at right
  have hspan : a+n ≤ preWord.length+times*x.spell.length := by change _ ≤ vol head+_; omega
  have delta : preWord.length+(a-preWord.length)=a := by change vol head+(a-vol head)=a; omega
  have words : fragmentSpelling w=preWord++(List.replicate (times+1) x.spell).flatten++suffix := by
    conv_lhs => rw [shape]
    simp [preWord,suffix,fragmentSpelling,List.flatMap_replicate]
  have capacity : a-preWord.length+n ≤ (List.replicate times x.spell).flatten.length := by simp; omega
  have shift := repeated_window preWord x.spell suffix times (a-preWord.length) n capacity
  dsimp only at shift
  rw [delta,←words] at shift
  refine ⟨?_,shift⟩
  change _ ≤ (fragmentSpelling w).length
  rw [words]; simp only [List.length_append,List.length_flatten,List.map_replicate,List.sum_replicate_nat,Nat.succ_mul];omega

private theorem uniform_certs (P X A B : List ℕ) (k v alpha : ℕ) (I : List (ℕ × ℕ)) (ops : List FragmentPass)
    (PL TL : ℕ → List ParseSymbol) (part : IsBMRDOutput k P.length (patternLevelOracle P ops) I v) (hk : 0<k)
    (cost : ed P X ≤ k) (pp : CompressionPath PL 0 ops) (tp : CompressionPath TL 0 ops)
    (p0 : PL 0=P.map ParseSymbol.letter) (t0 : TL 0=(A++X++B).map ParseSymbol.letter)
    (pf : (PL ops.length).length ≤ 1) (tf : (TL ops.length).length ≤ 1)
    (radius : (I.length+ed P X)*(2*ops.length+1)+ed P X < alpha) :
    ∃ J T : List (ℕ × ℕ), J.length=T.length ∧ IsSortedDisjoint J ∧ IsSortedDisjoint T ∧
      (∀ j∈J, j.2 ≤ P.length) ∧ (∀ t∈T, t.2 ≤ X.length) ∧ J.length ≤ I.length+ed P X ∧
      (∀ (i : ℕ) (h : i<J.length) (h' : i<T.length), frag P J[i].1 J[i].2=frag X T[i].1 T[i].2) ∧
      let PS := alignedDominants P ops (PL v) v 0 J
      let TS := alignedDominants X ops (TL v) v A.length T
      let text := A++X++B
      OrderedDominatingMarks P X A (PL v) (TL v) PS TS (alignedStiffenerMarks P ops v J T) ((I.length+ed P X)*(2*ops.length+1)+ed P X) ∧
      (StiffenerRunSplit P X A (PL v) (TL v) PS TS alpha ∨
        (∃ start, A.length<start ∧ start<A.length+P.length ∧ start+X.length ≤ text.length ∧
          frag text start (start+X.length)=X ∧ start∈Occ k P text) ∨
        ∃ x : ParseSymbol, 0<x.spell.length ∧ x.spell.length<P.length ∧
          (∀ i∈PS, (PL v)[i]?=some x) ∧ (∀ i∈TS, (TL v)[i]?=some x) ∧
          let first:=fragmentOwner (TL v) A.length
          let last:=fragmentOwner (TL v) (A.length+(X.length-1))
          (TL v)[last+1]?=some x ∧ (∃ i, first ≤ i ∧ i ≤ last ∧ (TL v)[i]?≠some x) ∧
          alpha ≤ last-first+1 ∧ ∀ j<alpha, (TL v)[first+j]?=some x ∧ (TL v)[last-j]?=some x) := by
  obtain ⟨J,T,len,sj,st,jv,tv,count,align,cert,_ps,ts,res⟩ :=
    PreservedSingle.single_certs P X A B k v alpha I ops PL TL part hk cost pp tp p0 t0 pf tf radius
  refine ⟨J,T,len,sj,st,jv,tv,count,align,cert,?_⟩
  rcases res with answer | ⟨x,positive,short,pu,tu,next,rest⟩
  · exact Or.inl answer
  right
  let w:=TL v
  let text:=A++X++B
  let first:=fragmentOwner w A.length
  let last:=fragmentOwner w (A.length+(X.length-1))
  by_cases all : ∀ i, first ≤ i → i ≤ last → w[i]?=some x
  · left
    have boundv : v ≤ ops.length := by
      have a := part.2.2.1 0 (by omega)
      rw [←a]; exact depth_le _ _
    have spelled : fragmentSpelling w=text := by
      have path := path_spelling TL 0 v ops tp boundv
      rw [Nat.zero_add,t0] at path
      simpa [w,text,fragmentSpelling,List.flatMap_map,Function.comp_def,ParseSymbol.spell] using path
    have positiveX : 0<X.length := by
      obtain ⟨i,im⟩ := ts
      obtain ⟨t,tin,_⟩ := Finset.mem_biUnion.mp im
      have mem : t∈T := List.mem_toFinset.mp tin
      have l := st.1 _ mem
      have h := tv _ mem
      omega
    have room : A.length+X.length ≤ vol w := by change _ ≤ (fragmentSpelling w).length; rw [spelled]; simp [text]
    obtain ⟨avail,equal⟩ := uniform_shift w A.length X.length x positiveX room all next
    change _ ≤ (fragmentSpelling w).length at avail
    rw [spelled] at avail equal
    have original : frag text A.length (A.length+X.length)=X := by simp [text,frag,List.append_assoc]
    let dest:=A.length+x.spell.length
    have eq : frag text dest (dest+X.length)=X := by
      rw [show dest+X.length=A.length+X.length+x.spell.length by dsimp [dest];omega,equal,original]
    have fit : dest+X.length ≤ text.length := by dsimp [dest];omega
    exact ⟨dest,by dsimp [dest];omega,by dsimp [dest];omega,fit,eq,
      by
        change dest ≤ text.length ∧ ∃ e, dest ≤ e ∧ e ≤ text.length ∧ ed P (frag text dest e) ≤ k
        exact ⟨by omega,dest+X.length,by omega,fit,by rw [eq]; exact cost⟩⟩
  · right
    push Not at all
    rcases rest with yes | ends
    · obtain ⟨j,valid,bound,miss⟩ := all
      exact False.elim (miss (yes j valid bound))
    · exact ⟨x,positive,short,pu,tu,next,all,ends⟩


private theorem swap_step (u v : ℤ × ℤ) (h : IsStep u v) : IsStep u.swap v.swap := by
  obtain ⟨a,b⟩ := u
  rcases h with rfl|rfl|rfl <;> simp [IsStep,Prod.swap]
private theorem swap_cost (f g : ℤ → ℕ) (u v : ℤ × ℤ) : stepCost f g u v=stepCost g f u.swap v.swap := by
  obtain ⟨a,b⟩ := u
  obtain ⟨c,d⟩ := v
  by_cases diag : c=a+1 ∧ d=b+1
  · obtain ⟨rfl,rfl⟩ := diag
    simp [stepCost,eq_comm]
  · have other : ¬(d=b+1 ∧ c=a+1) := by tauto
    simp [stepCost,Prod.ext_iff,diag,other]
private theorem transpose_cost (f g : ℤ → ℕ) (A : List (ℤ × ℤ)) :
    alnCost g f (A.map Prod.swap)=alnCost f g A := by
  induction A with
  | nil => rfl
  | cons u us ih =>
    cases us with
    | nil => rfl
    | cons v vs =>
      simpa [alnCost,edges,←swap_cost] using congrArg (stepCost f g u v+·) ih
private theorem edit_symm (X Y : List ℕ) : ed X Y=ed Y X := by
  apply congrArg sInf
  ext c
  have move (U V : List ℕ) (h : ∃ A, IsAlignment 0 (U.length:ℤ) 0 V.length A ∧ alnCost (chars U) (chars V) A=c) :
      ∃ A, IsAlignment 0 (V.length:ℤ) 0 U.length A ∧ alnCost (chars V) (chars U) A=c := by
    obtain ⟨A,⟨first,last,path⟩,cost⟩ := h
    refine ⟨A.map Prod.swap,⟨by simp [first],by simp [last],?_⟩,(transpose_cost _ _ _).trans cost⟩
    exact List.isChain_map_of_isChain Prod.swap swap_step path
  exact ⟨move X Y,move Y X⟩

private theorem period_length (Q : List ℕ) (n : ℕ) : (qpow Q n).length=n*Q.length := by simp [qpow]
private theorem power_add (Q : List ℕ) (a b : ℕ) : qpow Q (a+b)=qpow Q a++qpow Q b := by simp only [qpow,List.replicate_add,List.flatten_append]
private theorem smaller_suffix (Q : List ℕ) {a b : ℕ} (low : a ≤ b) : qpow Q a <:+ qpow Q b := by
  refine ⟨qpow Q (b-a),?_⟩
  rw [←power_add,show b-a+a=b by omega]
private theorem smaller_prefix (Q : List ℕ) {a b : ℕ} (low : a ≤ b) : qpow Q a <+: qpow Q b := by
  refine ⟨qpow Q (b-a),?_⟩
  rw [←power_add,show a+(b-a)=b by omega]
private theorem frag_split (W : List ℕ) (i j k : ℕ) (lo : i ≤ j) (hi : j ≤ k) :
    frag W i k = frag W i j++frag W j k := by
  have eq := List.take_add (l:=W.drop i) (i:=j-i) (j:=k-j)
  simpa only [frag,show j-i+(k-j)=k-i by omega,List.drop_drop,show i+(j-i)=j by omega] using eq

private theorem suffix_period_shift (A X B Q : List ℕ) (x : ParseSymbol) (a t : ℕ) (front base back : W)
    (apos : 0<a) (power : x.spell=qpow Q a) (tsmall : t ≤ x.spell.length) (qfit : Q.length ≤ X.length)
    (spelled : A++X++B=fragmentSpelling (front++x::((base++[x])++x::x::back)))
    (endpoint : A.length+X.length=vol front+x.spell.length+vol (base++[x])+t) :
    A.length+X.length+Q.length ≤ (A++X++B).length ∧
      frag (A++X++B) (A.length+Q.length) (A.length+X.length+Q.length)=shiftQ X Q.length := by
  let preword:=fragmentSpelling front++x.spell++fragmentSpelling base
  let postword:=fragmentSpelling back
  let text:=A++X++B
  let fin:=A.length+X.length
  let q:=Q.length
  have plen : preword.length=vol front+x.spell.length+vol base := by simp [preword,vol,Nat.add_assoc]
  have xlen : x.spell.length=a*q := by rw [power,period_length]
  have pos : q ≤ a*q := by simpa using Nat.mul_le_mul_right q apos
  have fpos : fin=preword.length+a*q+t := by
    change A.length+X.length=_
    rw [endpoint,plen,va]
    simp only [vc,vn,Nat.add_zero,←xlen];omega
  have body : text=preword++qpow Q (a+a+a)++postword := by
    rw [power_add,power_add,←power]
    simpa [text,preword,postword,fragmentSpelling,List.append_assoc] using spelled
  let n:=a+a+a-1
  have n3 : n+1=a+a+a := by dsimp [n];omega
  have a2 : a+a ≤ n := by dsimp [n];omega
  have span : a*q+a*q ≤ n*q := by simpa [Nat.add_mul] using Nat.mul_le_mul_right q a2
  have bound : fin-q-preword.length+q ≤ (List.replicate n Q).flatten.length := by
    change _ ≤ (qpow Q n).length
    rw [period_length]
    change fin-q-preword.length+q ≤ n*q
    omega
  have shifted := repeated_window preword Q postword n (fin-q-preword.length) q bound
  dsimp only at shifted
  change frag (preword++qpow Q (n+1)++postword) _ _=frag (preword++qpow Q (n+1)++postword) _ _ at shifted
  have st : preword.length+(fin-q-preword.length)=fin-q := by omega
  have plus : fin-q+q=fin := by dsimp [fin,q] at *;omega
  rw [n3,←body,st,plus] at shifted
  have cap : fin+q ≤ text.length := by
    rw [body]
    simp only [List.length_append,period_length,Nat.add_mul]
    change fin+q ≤ preword.length+(a*q+a*q+a*q)+postword.length
    omega
  have tpart (b c : ℕ) (bc : b ≤ c) (ok : c ≤ X.length) :
      frag text (A.length+b) (A.length+c)=frag X b c := by
    change ((A++X++B).drop (A.length+b)).take (A.length+c-(A.length+b))=(X.drop b).take (c-b)
    rw [show A.length+c-(A.length+b)=c-b by omega,cut_word _ _ _ _ _ (by omega)]
  have split := frag_split text (A.length+q) fin (fin+q) (by dsimp [fin,q];omega) (by omega)
  have tail : frag text (fin-q) fin=frag X (X.length-q) X.length := by
    rw [show fin-q=A.length+(X.length-q) by dsimp [fin,q];omega]
    exact tpart _ _ (by omega) le_rfl
  change fin+q ≤ text.length ∧ frag text (A.length+q) (fin+q)=shiftQ X q
  exact ⟨cap,by rw [split,shifted,tail,show frag text (A.length+q) fin=frag X q X.length from tpart _ _ qfit le_rfl];rfl⟩

private theorem layer_spell (w : ℕ → W) (ops : List FragmentPass) (v : ℕ) (S : List ℕ)
    (path : CompressionPath w 0 ops) (base : w 0=S.map ParseSymbol.letter) (boundv : v ≤ ops.length) :
    fragmentSpelling (w v)=S := by
  have full := path_spelling w 0 v ops path boundv
  rw [Nat.zero_add,base] at full
  simpa [fragmentSpelling,List.flatMap_map,Function.comp_def,ParseSymbol.spell] using full

theorem solution (P X A B : List ℕ) (k v alpha : ℕ) (I : List (ℕ × ℕ)) (ops : List FragmentPass)
    (PL TL : ℕ → List ParseSymbol) (part : IsBMRDOutput k P.length (patternLevelOracle P ops) I v) (hk : 0<k)
    (cost : ed P X ≤ k) (pp : CompressionPath PL 0 ops) (tp : CompressionPath TL 0 ops)
    (p0 : PL 0=P.map ParseSymbol.letter) (t0 : TL 0=(A++X++B).map ParseSymbol.letter)
    (pf : (PL ops.length).length ≤ 1) (tf : (TL ops.length).length ≤ 1)
    (radius : (I.length+ed P X)*(2*ops.length+1)+ed P X < alpha) (periods : 4*k<alpha) :
    ∃ J T : List (ℕ × ℕ), J.length=T.length ∧ IsSortedDisjoint J ∧ IsSortedDisjoint T ∧
      (∀ j∈J, j.2 ≤ P.length) ∧ (∀ t∈T, t.2 ≤ X.length) ∧ J.length ≤ I.length+ed P X ∧
      (∀ (i : ℕ) (h : i<J.length) (h' : i<T.length), frag P J[i].1 J[i].2=frag X T[i].1 T[i].2) ∧
      let p:=PL v
      let t:=TL v
      let PS:=alignedDominants P ops p v 0 J
      let TS:=alignedDominants X ops t v A.length T
      let text:=A++X++B
      OrderedDominatingMarks P X A (PL v) (TL v) PS TS (alignedStiffenerMarks P ops v J T) ((I.length+ed P X)*(2*ops.length+1)+ed P X) ∧
      (StiffenerRunSplit P X A p t PS TS alpha ∨
        (∃ start, A.length<start ∧ start<A.length+P.length ∧ start+X.length ≤ text.length ∧
          ed P (frag text start (start+X.length)) ≤ ed P X ∧ start∈Occ k P text) ∨
        ∃ x : ParseSymbol, 0<x.spell.length ∧ x.spell.length<P.length ∧
          (∀ i∈PS, p[i]?=some x) ∧ (∀ i∈TS, t[i]?=some x) ∧
          let first:=fragmentOwner t A.length
          let last:=fragmentOwner t (A.length+(X.length-1))
          t[last+1]?=some x ∧ alpha ≤ last-first+1 ∧
            (∀ j<alpha, t[first+j]?=some x ∧ t[last-j]?=some x) ∧ NearbyParseDefects P X A p t x k) := by
  obtain ⟨J,T,len,sj,st,jfit,tfit,num,eq,marks,rest⟩ :=
    uniform_certs P X A B k v alpha I ops PL TL part hk cost pp tp p0 t0 pf tf radius
  refine ⟨J,T,len,sj,st,jfit,tfit,num,eq,marks,?_⟩
  rcases rest with anchor|⟨start,lo,hi,lim,same,occ⟩|⟨x,positiveX,short,pdom,tdom,next,mixed,span,ends⟩
  · exact Or.inl anchor
  · exact Or.inr (Or.inl ⟨start,lo,hi,lim,by rw [same],occ⟩)
  right
  let p:=PL v
  let t:=TL v
  let text:=A++X++B
  have boundv : v ≤ ops.length := by
    have e := part.2.2.1 0 (by omega)
    rw [←e];exact depth_le _ _
  have spellP : fragmentSpelling p=P := layer_spell PL ops v P pp p0 boundv
  have spellT : fragmentSpelling t=text := layer_spell TL ops v text tp t0 boundv
  have posP := positive_layer PL ops v P pp p0 boundv
  have posT := positive_layer TL ops v text tp t0 boundv
  obtain ⟨front,core,back,d,u,shape,frontLen,dsmall,_,usmall,original,endLen,
    ⟨r,y,ys,rmin,ymiss,lead⟩,⟨s,z,zs,smin,zmiss,trail⟩⟩ :=
    mixed_geometry t A X B x alpha (by omega) spellT next mixed ends
  obtain ⟨Q,a,primitive,apos,power,whole,clipped⟩ :=
    token_periodic_decomposition x (List.length_pos_iff.mp positiveX)
  obtain ⟨pdec,perror⟩ := whole p (fun y m => List.length_pos_iff.mp (posP _ m))
  let Ps:=tokenPeriodicFactors x Q a [] [] 0 p
  change IsQDecomp Q (fragmentSpelling p) Ps at pdec
  rw [spellP] at pdec
  have corePos (z : ParseSymbol) (m : z∈core) : z.spell≠[] := by
    apply List.length_pos_iff.mp
    apply posT
    change z∈t
    rw [shape];simp [m]
  have bad : ∃ f∈core,f≠x := ⟨y,by rw [lead];simp,ymiss⟩
  obtain ⟨i0,n,j0,b,_,_,_,_,xdec,xerror,first,last⟩ := clipped core d u corePos bad
  let Xs:=tokenPeriodicFactors x Q a (qpow Q b++frag Q 0 j0) (frag Q i0 Q.length) n core
  change IsQDecomp Q (x.spell.drop d++fragmentSpelling core++x.spell.take u) Xs at xdec
  rw [←original] at xdec
  have rp : r ≤ r*a := by simpa using Nat.mul_le_mul_left r apos
  have sp : s ≤ s*a := by simpa using Nat.mul_le_mul_left s apos
  have head : qpow Q (4*k) <:+ Xs.headD [] :=
    (smaller_suffix Q (by omega)).trans (first r y ys ymiss lead)
  have tail : qpow Q (4*k) <+: Xs.getLastD [] :=
    (smaller_prefix Q (by omega)).trans (last s z zs zmiss trail)
  by_cases far : IsFar (k*Q.length) Xs Ps
  · left
    have result := lemma_7_8 k hk X P (by rw [edit_symm];exact cost) Q primitive Xs Ps xdec pdec head tail far
    rw [edit_symm (shiftQ X Q.length) P,edit_symm X P] at result
    have qpos := List.length_pos_iff.mpr primitive.1
    have qfit : Q.length ≤ x.spell.length := by
      rw [power,period_length];simpa using Nat.mul_le_mul_right Q.length apos
    have someR : 0<r := by omega
    have someS : 0<s := by omega
    have xfit : x.spell.length ≤ X.length := by
      have m := congrArg List.length original
      have coreLen : x.spell.length ≤ vol core := by
        rw [lead,va,vr];have h : x.spell.length ≤ r*x.spell.length := by simpa using Nat.mul_le_mul_right x.spell.length someR
        omega
      simp only [List.length_append] at m
      change X.length=(x.spell.drop d).length+vol core+(x.spell.take u).length at m
      omega
    let base:=zs++z::List.replicate (s-1) x
    have baseEq : core=base++[x] := by
      rw [trail,show s=(s-1)+1 by omega,List.replicate_succ']
      simp [base,List.append_assoc]
    have wform : text=fragmentSpelling (front++x::((base++[x])++x::x::back)) := by rw [←spellT,shape,baseEq]
    obtain ⟨cap,raw⟩ := suffix_period_shift A X B Q x a u front base back apos power usmall (qfit.trans xfit) wform (by rwa [←baseEq])
    let start:=A.length+Q.length
    have ff : start+X.length=A.length+X.length+Q.length := by dsimp [start];omega
    have valid : start+X.length ≤ text.length := by rw [ff];exact cap
    have better : ed P (frag text start (start+X.length)) ≤ ed P X := by rw [ff];exact raw ▸ result
    refine ⟨start,by dsimp [start];omega,by dsimp [start];omega,valid,better,?_⟩
    exact ⟨by omega,start+X.length,by omega,valid,better.trans cost⟩
  · right
    refine ⟨x,positiveX,short,pdom,tdom,next,span,ends,?_⟩
    unfold IsFar at far
    push Not at far
    obtain ⟨i,j,ipos,ival,iodd,jpos,jval,jodd,near⟩ := far
    have piv : j<Ps.length := by omega
    have tiv : i<Xs.length := by omega
    obtain ⟨pl,py,pr,pshape,pdiff,ptag,ploc,pend⟩ := perror j piv jodd
    obtain ⟨tl,ty,tr,tshape,tdiff,ttag,tloc,tend⟩ := xerror i tiv iodd
    let tpre:=front++x::tl
    let tpost:=tr++x::x::back
    have realShape : t=tpre++ty::tpost := by rw [shape,tshape];simp [tpre,tpost,List.append_assoc]
    have coords : A.length+(x.spell.drop d).length+vol tl=vol tpre := by
      simp only [tpre,va,vc,List.length_drop];omega
    refine ⟨Q,a,Xs,Ps,i,j,pl,pr,tpre,tpost,py,ty,primitive,apos,power,xdec,pdec,head,tail,
      ipos,ival,iodd,jpos,jval,jodd,pshape,realShape,pdiff,tdiff,?_,?_,ploc,pend,?_,?_,near⟩
    · rw [List.getElem?_eq_getElem piv];exact congrArg some ptag
    · rw [List.getElem?_eq_getElem tiv];exact congrArg some ttag
    · change A.length+startPos Xs i=vol tpre
      change startPos Xs i=(x.spell.drop d).length+vol tl at tloc
      rw [tloc,←coords];omega
    · change A.length+endPos Xs i=vol tpre+ty.spell.length
      change endPos Xs i=(x.spell.drop d).length+vol tl+ty.spell.length at tend
      rw [tend,←coords];omega
