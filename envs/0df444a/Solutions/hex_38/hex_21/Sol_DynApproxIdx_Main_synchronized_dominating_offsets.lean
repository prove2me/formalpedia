-- Prove2me | solution 1 for DynApproxIdx.Main.synchronized_dominating_offsets
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-09T16:22:29.833671+00:00
-- url     : https://prove2.me/submissions/4af03d48-c783-417f-9af1-6d707781e39f

import Definitions.hex_8d.hex_7c.Def_DynApproxIdx_Main_DominatingOffsets
import Theorems.hex_60.hex_8b.Thm_DynApproxIdx_Main_context_insensitive_fragment_cover

open DynApproxIdx.Main PMEdits.Main

private abbrev W := List ParseSymbol
private theorem vletters (P : List ℕ) : (fragmentSpelling (P.map ParseSymbol.letter)).length=P.length := by
  simp [fragmentSpelling,List.flatMap_map,ParseSymbol.spell]

private theorem letter_word (p : List ℕ) (l r : ℕ) (ok : l ≤ r) :
    p=p.take l++frag p l r++p.drop r := by
  have eq := List.take_append_drop (r-l) (p.drop l)
  rw [List.drop_drop,show l+(r-l)=r by omega] at eq
  rw [frag,List.append_assoc,eq,List.take_append_drop]

private abbrev vol (s : W) := (fragmentSpelling s).length
@[local simp] private theorem vc (x : ParseSymbol) (s : W) : vol (x::s)=x.spell.length+vol s := by simp [vol,fragmentSpelling]
@[local simp] private theorem va (a b : W) : vol (a++b)=vol a+vol b := by simp [vol,fragmentSpelling]
@[local simp] private theorem vn : vol []=0 := rfl
@[local simp] private theorem vr (x : ParseSymbol) (n : ℕ) : vol (List.replicate n x)=n*x.spell.length := by simp [vol,fragmentSpelling]

private theorem owner_at (p b : W) (x : ParseSymbol) (t : ℕ) (low : vol p ≤ t)
    (high : t < vol p+x.spell.length) : fragmentOwner (p++x::b) t=p.length := by
  induction p generalizing t with
  | nil => simpa [fragmentOwner] using high
  | cons y ys ih =>
    simp only [vc] at low high
    rw [List.cons_append,fragmentOwner,if_neg (by omega)]
    rw [ih _ (by omega) (by omega)]
    simp [Nat.add_comm]

private theorem mark_image (s : W) (j off : ℕ) (ps : List FragmentPiece) :
    pieceDominants s j off ps=(dominatingOffsets j ps).image (fun t => fragmentOwner s (off+t)) := by
  induction ps generalizing off with
  | nil => simp [pieceDominants,dominatingOffsets]
  | cons p ps ih =>
    by_cases eq : p.level=j <;>
      simp [pieceDominants,dominatingOffsets,eq,fragmentHat,ih,Finset.image_union,Finset.image_image,Function.comp_def,Nat.add_assoc]

private theorem repeated_node (a b : W) (x : ParseSymbol) (n t : ℕ) (lt : t<n*x.spell.length) :
    let w := a++List.replicate n x++b
    let i := fragmentOwner w (vol a+t)
    let e := (t/x.spell.length+1)*x.spell.length
    t<e ∧ e≤n*x.spell.length ∧ w[i]?=some x ∧ vol (w.take (i+1))=vol a+e := by
  let q := x.spell.length
  let k := t/q
  have pos : 0<q := by
    by_contra! h
    have z : x.spell.length=0 := by omega
    simp [z] at lt
  have kin : k<n := (Nat.div_lt_iff_lt_mul pos).mpr lt
  have low : k*q≤t := Nat.div_mul_le_self t q
  have rem := Nat.mod_lt t pos
  have decomp : k*q+t%q=t := by simpa [k,Nat.mul_comm] using Nat.div_add_mod t q
  have high : t<k*q+q := by omega
  have lim : (k+1)*q ≤ n*q := Nat.mul_le_mul_right q kin
  let pre := a++List.replicate k x
  let suf := List.replicate (n-k-1) x++b
  have wform : a++List.replicate n x++b=pre++x::suf := by
    have nums : n=k+(n-k-1+1) := by omega
    calc
      _ = a++(List.replicate k x++List.replicate (n-k-1+1) x)++b := by rw [←List.replicate_add,←nums]
      _ = _ := by simp [pre,suf,List.replicate_succ,List.append_assoc]
  have whereAt : fragmentOwner (pre++x::suf) (vol a+t)=pre.length := by
    apply owner_at
    · change vol (a++List.replicate k x) ≤ _; simp only [va,vr]; exact Nat.add_le_add_left low _
    · change _ < vol (a++List.replicate k x)+x.spell.length; simp only [va,vr,Nat.add_assoc]; exact Nat.add_lt_add_left high _
  have endForm : (pre++x::suf).take (pre.length+1)=pre++[x] := by
    have form : pre++x::suf=(pre++[x])++suf := by simp
    rw [form,show pre.length+1=(pre++[x]).length by simp,List.take_left]
  dsimp only
  rw [wform,whereAt,endForm]
  refine ⟨by change t<(k+1)*q; rwa [Nat.succ_mul],lim,?_,?_⟩
  · simp
  · simp [pre,k,q,Nat.succ_mul]

private theorem piece_matches (PL TL : ℕ → W) (v po toff : ℕ) (ps : List FragmentPiece)
    (ploc : CoverLocated PL po ps) (tloc : CoverLocated TL toff ps) (d : ℕ) (hit : d∈dominatingOffsets v ps) :
    let pi := fragmentOwner (PL v) (po+d)
    let ti := fragmentOwner (TL v) (toff+d)
    ∃ (sym : ParseSymbol) (e : ℕ), d<e ∧ e≤(coverSpelling ps).length ∧
      (PL v)[pi]?=some sym ∧ (TL v)[ti]?=some sym ∧
      vol ((PL v).take (pi+1))=po+e ∧ vol ((TL v).take (ti+1))=toff+e := by
  induction ps generalizing po toff d with
  | nil => simp [dominatingOffsets] at hit
  | cons p ps ih =>
    change d∈(_ ∪ _) at hit
    rcases Finset.mem_union.mp hit with now | later
    · by_cases atV : p.level=v
      · have member : d<vol p.tokens := by simpa [atV] using now
        obtain ⟨_,a,b,pw,poff⟩ := ploc.1
        obtain ⟨_,c,f,tw,tstart⟩ := tloc.1
        rw [atV] at pw tw
        change vol a=po at poff
        change vol c=toff at tstart
        have less : d<p.arity*p.symbol.spell.length := by simpa [FragmentPiece.tokens] using member
        have pNode := repeated_node a b p.symbol p.arity d less
        have tNode := repeated_node c f p.symbol p.arity d less
        let e := (d/p.symbol.spell.length+1)*p.symbol.spell.length
        let pi := fragmentOwner (PL v) (po+d)
        let ti := fragmentOwner (TL v) (toff+d)
        have pd : d<e ∧ e≤vol p.tokens ∧ (PL v)[pi]?=some p.symbol ∧ vol ((PL v).take (pi+1))=po+e := by
          simpa only [e,pi,pw,←poff,FragmentPiece.tokens,vr] using pNode
        have td : d<e ∧ e≤vol p.tokens ∧ (TL v)[ti]?=some p.symbol ∧ vol ((TL v).take (ti+1))=toff+e := by
          simpa only [e,ti,tw,←tstart,FragmentPiece.tokens,vr] using tNode
        refine ⟨p.symbol,e,pd.1,?_,pd.2.2.1,td.2.2.1,pd.2.2.2,td.2.2.2⟩
        have ee : (coverSpelling (p::ps)).length=vol p.tokens+(coverSpelling ps).length := by simp [coverSpelling,vol]
        rw [ee]; omega
      · simp [atV] at now
    · obtain ⟨d',mem,rfl⟩ := Finset.mem_image.mp later
      obtain ⟨sym,e,above,cap,pt,tt,pe,te⟩ := ih _ _ ploc.2 tloc.2 d' mem
      refine ⟨sym,vol p.tokens+e,by change vol p.tokens+d' < _; omega,?_,?_,?_,?_,?_⟩
      · change _ ≤ (fragmentSpelling p.tokens++coverSpelling ps).length
        simp only [List.length_append]; change _ ≤ vol p.tokens+_; omega
      · simpa only [Nat.add_assoc] using pt
      · simpa only [Nat.add_assoc] using tt
      · simpa only [vol,Nat.add_assoc] using pe
      · simpa only [vol,Nat.add_assoc] using te

private theorem layer_letters (s : List ℕ) (l r : ℕ) : layerSlice (s.map ParseSymbol.letter) l r=(frag s l r).map ParseSymbol.letter := by
  simp [layerSlice,frag]

theorem solution (P X A B : List ℕ) (u t : ℕ × ℕ) (v : ℕ) (ops : List FragmentPass)
    (PL TL : ℕ → List ParseSymbol) (p0 : PL 0=P.map ParseSymbol.letter) (t0 : TL 0=(A++X++B).map ParseSymbol.letter)
    (pp : CompressionPath PL 0 ops) (tp : CompressionPath TL 0 ops)
    (pu : u.1<u.2) (pr : u.2≤P.length) (xt : t.1<t.2) (xr : t.2≤X.length)
    (copy : frag P u.1 u.2=frag X t.1 t.2)
    (cut : ∀ i < ilen u, ed (frag P 0 (u.2-i)) (frag X 0 (t.2-i))+
      ed (frag P (u.2-i) P.length) (frag X (t.2-i) X.length)=ed P X) :
    let D := blockDominatingOffsets P ops v u
    D=blockDominatingOffsets X ops v t ∧
    blockDominants P ops (PL v) v 0 u=D.image (fun d => fragmentOwner (PL v) (u.1+d)) ∧
    blockDominants X ops (TL v) v A.length t=D.image (fun d => fragmentOwner (TL v) (A.length+t.1+d)) ∧
    ∀ d∈D, ∃ (x : ParseSymbol) (e : ℕ), d<e ∧ e≤ ilen u ∧
      let pi := fragmentOwner (PL v) (u.1+d)
      let ti := fragmentOwner (TL v) (A.length+t.1+d)
      (PL v)[pi]?=some x ∧ (TL v)[ti]?=some x ∧
      (fragmentSpelling ((PL v).take (pi+1))).length=u.1+e ∧
      (fragmentSpelling ((TL v).take (ti+1))).length=A.length+(t.1+e) ∧
      ed (frag P 0 (u.1+e)) (frag X 0 (t.1+e))+
        ed (frag P (u.1+e) P.length) (frag X (t.1+e) X.length)=ed P X := by
  let s := (frag P u.1 u.2).map ParseSymbol.letter
  let ps := fragmentCover 0 s ops
  have eq : blockDominatingOffsets P ops v u=blockDominatingOffsets X ops v t := by simp [blockDominatingOffsets,layer_letters,copy]
  refine ⟨eq,?_,?_,?_⟩
  · simpa only [blockDominants,blockDominatingOffsets,Nat.zero_add] using mark_image (PL v) v (0+u.1) (fragmentCover 0 (layerSlice (P.map ParseSymbol.letter) u.1 u.2) ops)
  · rw [eq]; exact mark_image _ _ _ _
  · intro d hd
    have mem : d∈dominatingOffsets v ps := by simpa [blockDominatingOffsets,layer_letters,ps,s] using hd
    have pSpan : (frag P u.1 u.2).length=u.2-u.1 := by simp [frag]; omega
    have xSpan : (frag X t.1 t.2).length=t.2-t.1 := by simp [frag]; omega
    have coincide : u.2-u.1=t.2-t.1 := by rw [←pSpan,←xSpan,copy]
    obtain ⟨words,works⟩ := context_insensitive_fragment_cover 0 s ops
    have pspl : PL 0=(P.take u.1).map ParseSymbol.letter++s++(P.drop u.2).map ParseSymbol.letter := by
      rw [p0]
      simpa only [s,List.map_append] using congrArg (List.map ParseSymbol.letter) (letter_word P u.1 u.2 pu.le)
    have tspl : TL 0=(A++X.take t.1).map ParseSymbol.letter++s++(X.drop t.2++B).map ParseSymbol.letter := by
      rw [t0]
      have raw : A++X++B=(A++X.take t.1)++frag X t.1 t.2++(X.drop t.2++B) := by
        simpa only [List.append_assoc] using congrArg (fun w : List ℕ => A++w++B) (letter_word X t.1 t.2 xt.le)
      simpa only [s,copy,List.map_append] using congrArg (List.map ParseSymbol.letter) raw
    have ph := (works _ _ _ pp pspl).1
    have th := (works _ _ _ tp tspl).1
    rw [vletters,List.length_take_of_le (pu.le.trans pr)] at ph
    rw [vletters,List.length_append,List.length_take_of_le (xt.le.trans xr)] at th
    obtain ⟨sym,e,high,lim,pi,ti,pend,tend⟩ := piece_matches PL TL v u.1 (A.length+t.1) ps ph th d mem
    have cap : e≤u.2-u.1 := by simpa only [ps,words,s,vletters,pSpan] using lim
    have q : u.2-(u.1+e)< ilen u := by unfold ilen; omega
    have fact := cut (u.2-(u.1+e)) q
    have ppos : u.2-(u.2-(u.1+e))=u.1+e := by omega
    have tpos : t.2-(u.2-(u.1+e))=t.1+e := by omega
    rw [ppos,tpos] at fact
    exact ⟨sym,e,high,cap,pi,ti,pend,by simpa only [Nat.add_assoc] using tend,fact⟩
