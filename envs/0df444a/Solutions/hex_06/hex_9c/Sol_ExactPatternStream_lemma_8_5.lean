-- Prove2me | solution 1 for ExactPatternStream.lemma_8_5
-- status  : ACCEPTED   (prove)
-- author  : @cecece
-- created : 2026-12-02T21:06:37.968253+00:00
-- url     : https://prove2.me/submissions/84c0e931-10b5-4e9c-83e7-9151b28ba0af

import Mathlib
import Definitions.hex_35.hex_14.Def_ExactPatternStream_Pad
import Definitions.hex_c2.hex_9e.Def_ExactPatternStream_Build
import Theorems.hex_0d.hex_4d.Thm_ExactPatternStream_lemma_4_7
import Definitions.hex_98.hex_87.Def_ExactPatternStream_Candidates
import Definitions.hex_b1.hex_0e.Def_ExactPatternStream_SeededHash
import Theorems.hex_cd.hex_a6.Thm_ExactPatternStream_lemma_7_6
import Theorems.hex_0e.hex_39.Thm_ExactPatternStream_lemma_7_7
import Theorems.hex_bd.hex_79.Thm_ExactPatternStream_lemma_8_1
import Theorems.hex_f1.hex_b7.Thm_ExactPatternStream_lemma_8_4

namespace ExactPatternStream.Proof85CompletenessProof
open ExactPatternStream

theorem shift_mono (c p : ℕ) (zs : List ℕ) {i j : ℕ} (h : i ≤ j) :
    padShift c i p zs  ≤  padShift c j p zs := by
  induction zs generalizing p with
  | nil => rfl
  | cons a zs ih =>
    simp only [padShift]
    split_ifs <;> first | omega | exact Nat.add_le_add_left (ih _) _

theorem rho_strict {α : Type*} [DecidableEq α] (S : List α) (A : List Bool)
    (u : α) (c : ℕ) (v : α) : StrictMono (padRho S A u c v) := by
  intro i j hij
  exact Nat.add_lt_add_of_lt_of_le hij (shift_mono c 0 _ hij.le)

theorem expand_eq {α : Type*} (S : List α) (ρ : ℕ → ℕ) (z : α) (hm : StrictMono ρ)
    {j : ℕ} (hj : j<S.length) :
    (expand S ρ z).getD (ρ j) z=S.getD j z := by
  have he : (List.range S.length).find? (fun i => ρ i == ρ j)=some j := by
    cases h : (List.range S.length).find? (fun i => ρ i == ρ j) with
    | none =>
      have hbad := List.find?_eq_none.mp h j (List.mem_range.mpr hj)
      simp at hbad
    | some k =>
      have htest := List.find?_some h
      change (ρ k == ρ j)=true at htest
      exact congrArg some (hm.injective (beq_iff_eq.mp htest))
  have hbound := hm hj
  simp [expand,List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_range,hbound,he]

theorem expand_other {α : Type*} (S : List α) (ρ : ℕ → ℕ) (z : α) (j : ℕ)
    (hn : ∀ i<S.length, ρ i≠j) : (expand S ρ z).getD j z=z := by
  have he : (List.range S.length).find? (fun i => ρ i == j)=none := by
    apply List.find?_eq_none.mpr
    intro k hk
    simp [hn k (List.mem_range.mp hk)]
  by_cases hj : j<ρ S.length <;>
    simp [expand,List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_range,hj,he]

/-- Equal intervals of payloads, with identical relative images of every boundary,
expand to equal payload intervals. This also covers the padding lying between two payloads. -/
theorem expand_aligned {α : Type*} (S T : List α) (r t : ℕ → ℕ) (z : α)
    (hr : StrictMono r) (ht : StrictMono t) (a b n : ℕ) (ha : a+n ≤ S.length) (hb : b+n ≤ T.length)
    (hs : slice S a (a+n)=slice T b (b+n))
    (hpos : ∀ j ≤ n, r (a+j)-r a=t (b+j)-t b) :
    slice (expand S r z) (r a) (r (a+n)) = slice (expand T t z) (t b) (t (b+n)) := by
  have slen (A : List α) {i j : ℕ} (h : j ≤ A.length) :
      (slice A i j).length=j-i := by simp [slice]; omega
  have hA : r (a+n) ≤ (expand S r z).length := by simpa [expand] using hr.monotone ha
  have hB : t (b+n) ≤ (expand T t z).length := by simpa [expand] using ht.monotone hb
  apply List.ext_getElem (by rw [slen _ hA,slen _ hB,hpos n le_rfl])
  intro i hi hj
  rw [slen _ hA] at hi
  rw [slen _ hB] at hj
  have hx : r a+i<r (a+n) := by omega
  have hy : t b+i<t (b+n) := by omega
  have raw (j : ℕ) (h : j<n) : S.getD (a+j) z=T.getD (b+j) z := by
    have hm : j<(slice S a (a+n)).length := by rw [slen _ ha]; omega
    have he := List.getElem_of_eq hs hm
    simpa [slice,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem (show a+j<S.length by omega),
      List.getElem?_eq_getElem (show b+j<T.length by omega)] using he
  have heq : (expand S r z).getD (r a+i) z = (expand T t z).getD (t b+i) z := by
    by_cases he : ∃ j<n, r (a+j)=r a+i
    · obtain ⟨j,hj',h1⟩ := he
      have h₂ := hpos j hj'.le
      have hm : t b ≤ t (b+j) := ht.monotone (by omega)
      have h2 : t (b+j)=t b+i := by omega
      rw [← h1,← h2,expand_eq _ _ _ hr (by omega),expand_eq _ _ _ ht (by omega)]
      exact raw _ hj'
    · rw [expand_other,expand_other]
      · intro k _ hk
        have hka : b ≤ k := ht.le_iff_le.mp (by omega)
        have hkb : k<b+n := ht.lt_iff_lt.mp (by omega)
        apply he
        refine ⟨k-b,by omega,?_⟩
        have h := hpos (k-b) (by omega)
        rw [show b+(k-b)=k by omega] at h
        have := hr.monotone (show a ≤ a+(k-b) by omega)
        omega
      · intro k _ hk
        have hka : a ≤ k := hr.le_iff_le.mp (by omega)
        have hkb : k<a+n := hr.lt_iff_lt.mp (by omega)
        exact he ⟨k-a,by omega,by rwa [show a+(k-a)=k by omega]⟩
  simpa [slice,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem (hx.trans_le hA),
    List.getElem?_eq_getElem (hy.trans_le hB)] using heq

end ExactPatternStream.Proof85CompletenessProof

namespace ExactPatternStream.Proof85CompletenessProof
open ExactPatternStream

theorem leaves_append (P T : List ParseTree) : leavesOf (P++T)=leavesOf P ++ leavesOf T := by
  simp [leavesOf]

theorem prefix_split {A : Type*} (s : List A) (i j : ℕ) (h : i ≤ j) :
    s.take j=s.take i++slice s i j := by
  unfold slice
  rw [← List.take_add, Nat.add_sub_of_le h]

theorem position_split {α : Type*} (S : List α) (r : ℕ → ℕ) (h : StrictMono r)
    (pad : α) (q : ℕ) (hq : q<S.length) :
    let H:=expand S r pad
    slice H (r q) (r (q+1)) =
      S[q] :: List.replicate (r (q+1)-r q-1) pad := by
  let H := expand S r pad
  have hspan : r q<r (q+1) := h (Nat.lt_succ_self q)
  have hmax : r (q+1) ≤ H.length := by simpa [H,expand] using h.monotone hq
  have hlen : (slice H (r q) (r (q+1))).length = r (q+1)-r q := by simp [slice]; omega
  change slice H (r q) (r (q+1)) = _
  have hlenR : (slice H (r q) (r (q+1))).length=(S[q] :: List.replicate (r (q+1)-r q-1) pad).length := by
    rw [hlen]; simp only [List.length_cons,List.length_replicate]; omega
  apply List.ext_getElem hlenR
  intro i hi _
  rw [hlen] at hi
  have hxi : r q+i<H.length := by omega
  cases i with
  | zero =>
    have he := expand_eq S r pad h hq
    simpa [H,slice,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem (show r q<H.length by omega),
      List.getElem?_eq_getElem hq] using he
  | succ i =>
    have he := expand_other S r pad (r q+(i+1)) (by
      intro k _ hk
      have hl : q<k := h.lt_iff_lt.mp (by omega)
      have hu : k<q+1 := h.lt_iff_lt.mp (by omega)
      omega)
    simpa [slice,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hxi,H] using he

theorem erase_pad_leaves (i w n : ℕ) :
    erase (leavesOf (List.replicate n (ParseTree.padding i w))) .hash=[] := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simpa [List.replicate_succ,leavesOf,ParseTree.leaves,erase,List.filter_append] using ih

/-- Padding before an original node cannot change any raw letter before it. -/
theorem erased_prefix (S : List ParseTree) (r : ℕ→ℕ) (h : StrictMono r) (hz : r 0=0)
    (i w q : ℕ) (hq : q ≤ S.length) :
    erase (leavesOf ((expand S r (.padding i w)).take (r q))) .hash =
      erase (leavesOf (S.take q)) .hash := by
  induction q with
  | zero => simp [hz]
  | succ q ih =>
    specialize ih (by omega)
    let H := expand S r (.padding i w)
    have hs := position_split S r h (.padding i w) q hq
    rw [prefix_split H (r q) (r (q+1)) (h.monotone (by omega)),hs,
      List.take_succ_eq_append_getElem (by omega : q<S.length)]
    simp only [leaves_append,List.singleton_append]
    change erase (leavesOf (H.take (r q)) ++ (S[q].leaves ++
      leavesOf (List.replicate (r (q+1)-r q-1) (.padding i w)))) .hash = _
    simp only [erase,List.filter_append] at ih ⊢
    rw [ih]
    have hp := erase_pad_leaves i w (r (q+1)-r q-1)
    simp only [erase] at hp
    simp [hp,leavesOf,ParseTree.leaves]

end ExactPatternStream.Proof85CompletenessProof

namespace ExactPatternStream.Proof85CompletenessProof
open ExactPatternStream

theorem flat_length {A B : Type*} (f : A → List B) (xs : List A) (q : ℕ)
    (h : ∀ x ∈ xs, (f x).length = q) : (xs.flatMap f).length = xs.length*q := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp [h x (by simp), ih (fun a ha => h a (by simp [ha])), Nat.add_mul, Nat.add_comm]

theorem flat_take_drop {A B : Type*} (f : A → List B) (xs : List A) (q k : ℕ)
    (h : ∀ x ∈ xs, (f x).length = q) :
    (xs.flatMap f).take (k*q) = (xs.take k).flatMap f ∧
    (xs.flatMap f).drop (k*q) = (xs.drop k).flatMap f := by
  induction xs generalizing k with
  | nil => simp
  | cons x xs ih =>
    cases k with
    | zero => simp
    | succ k =>
      obtain ⟨ht, hd⟩ := ih k (fun a ha => h a (by simp [ha]))
      have hx := h x (by simp)
      simp [Nat.succ_mul, List.take_append, List.drop_append, hx, ht, hd]


/-- An unfinished fingerprint stops within the next real node, or in the unchanged suffix. -/
private theorem next_part (S : List ParseTree) (tail : List Leaf) {q w d : ℕ} (hq : q<S.length)
    (hd : d ≤ w) (hw : ∀ t∈S, t.leaves.length=w) :
    ((leavesOf S++tail).drop (q*w)).take d = S[q].leaves.take d := by
  have hl : q*w ≤ (leavesOf S).length := by
    rw [leavesOf,flat_length _ _ w hw]
    exact Nat.mul_le_mul_right _ hq.le
  have hh := (flat_take_drop ParseTree.leaves S w q hw).2
  rw [List.drop_append, Nat.sub_eq_zero_of_le hl,List.drop_zero,leavesOf,hh,
    ← List.getElem_cons_drop hq,List.flatMap_cons,List.append_assoc]
  apply List.take_append_of_le_length
  rwa [hw _ (List.getElem_mem hq)]

theorem expanded_width (S : List ParseTree) (r : ℕ→ℕ) (i w : ℕ)
    (hw : ∀ t∈S, t.leaves.length=w) : ∀ t∈expand S r (.padding i w), t.leaves.length=w := by
  intro t ht
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp ht
  split
  · rename_i a he
    have ha := List.mem_of_find?_eq_some he
    simp only [List.mem_range] at ha
    simpa [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem ha] using hw _ (List.getElem_mem ha)
  · simp [ParseTree.leaves]

/-- At the mapped boundary, the same next d leaves are visible and the erased prefixes end
at the same raw position. The suffix after the last completed node may have arbitrary length. -/
theorem endpoint_transport (S : List ParseTree) (r : ℕ→ℕ) (hr : StrictMono r) (h0 : r 0=0)
    (tail : List Leaf) (i w q d : ℕ) (hq : q ≤ S.length) (hd : d ≤ w)
    (hw : ∀ t∈S, t.leaves.length=w) :
    let H:=expand S r (.padding i w)
    let X:=leavesOf S++tail
    let Y:=leavesOf H++tail
    (Y.drop (r q*w)).take d = (X.drop (q*w)).take d ∧
    erase (Y.take (r q*w+d)) .hash = erase (X.take (q*w+d)) .hash := by
  let H:=expand S r (.padding i w)
  have hH := expanded_width S r i w hw
  have hlen : H.length=r S.length := by simp [H,expand]
  have he := eq_or_lt_of_le hq
  have hh : ((leavesOf H++tail).drop (r q*w)).take d=((leavesOf S++tail).drop (q*w)).take d := by
    rcases he with rfl|h
    · have lS : (leavesOf S).length=S.length*w := flat_length _ _ _ hw
      have lH : (leavesOf H).length=r S.length*w := (flat_length _ _ _ hH).trans (by rw [hlen])
      rw [← lH,← lS,List.drop_left,List.drop_left]
    · have hq' : r q<H.length := (hr h).trans_eq hlen.symm
      rw [next_part H tail hq' hd hH,next_part S tail h hd hw]
      have hc := expand_eq S r (.padding i w) hr h
      change H.getD (r q) (.padding i w) = S.getD q (.padding i w) at hc
      have hx : H[r q]=S[q] := by
        simpa only [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem h,
          List.getElem?_eq_getElem hq',Option.getD_some] using hc
      rw [hx]
  have pre (G : List ParseTree) (k : ℕ) (hk : k ≤ G.length) (hg : ∀ t∈G,t.leaves.length=w) :
      (leavesOf G++tail).take (k*w)=leavesOf (G.take k) := by
    rw [List.take_append_of_le_length]
    · exact (flat_take_drop _ G w k hg).1
    · change k*w ≤ (G.flatMap ParseTree.leaves).length
      rw [flat_length _ _ _ hg]; exact Nat.mul_le_mul_right w hk
  refine ⟨hh,?_⟩
  change erase ((leavesOf H++tail).take (r q*w+d)) _ = erase ((leavesOf S++tail).take (q*w+d)) _
  rw [List.take_add,List.take_add,hh,pre S q hq hw,pre H (r q) ((hr.monotone hq).trans_eq hlen.symm) hH]
  simpa only [erase,List.filter_append] using congrArg (· ++ erase (((leavesOf S++tail).drop (q*w)).take d) .hash)
    (erased_prefix S r hr h0 i w q hq)

end ExactPatternStream.Proof85CompletenessProof

namespace ExactPatternStream.Proof85CompletenessProof
open ExactPatternStream

def chunks {A B : Type*} (f : List A → B) (S : List A) (g : ℕ) : List B :=
  (List.range (S.length/g)).map fun j => f (slice S (j*g) ((j+1)*g))

private theorem slice_of_slice {A : Type*} (S : List A) (a n i j : ℕ) (hi : i ≤ j) (hj : j ≤ n) :
    slice (slice S a (a+n)) i j=slice S (a+i) (a+j) := by
  simp only [slice,Nat.add_sub_cancel_left,List.drop_take,List.drop_drop,List.take_take]
  congr 1
  omega

private theorem window {A : Type*} (P T : List A) (p t n : ℕ)
    (h : slice P p (p+n)=slice T t (t+n)) (i j : ℕ) (hi : i ≤ j) (hj : j ≤ n) :
    slice P (p+i) (p+j)=slice T (t+i) (t+j) := by
  simpa only [slice_of_slice _ _ _ _ _ hi hj] using congrArg (fun s => slice s i j) h

/-- An aligned copy of the padded pattern suffix yields the same complete parent groups
and the same residual following those groups. -/
theorem groups_and_remainder {A B : Type*} (f : List A → B) (P T : List A) (g k : ℕ)
    (hg : 0<g) (hfirst : g ≤ P.length) (hend : k*g+(P.length-g) ≤ T.length)
    (heq : slice P g P.length=slice T (k*g) (k*g+(P.length-g))) :
    let m:=P.length/g-1
    slice (chunks f P g) 1 (1+m)=slice (chunks f T g) k (k+m) ∧
    slice P ((m+1)*g) P.length=slice T ((k+m)*g) (k*g+(P.length-g)) := by
  let m:=P.length/g-1
  let n:=P.length-g
  have hq : 1 ≤ P.length/g := (Nat.le_div_iff_mul_le hg).mpr (by simpa using hfirst)
  have hp : (m+1)*g ≤ P.length := by dsimp [m]; rw [Nat.sub_add_cancel hq]; exact Nat.div_mul_le_self _ _
  have hp' : m*g ≤ n := by dsimp [n]; rw [Nat.add_mul,one_mul] at hp; omega
  have ht : k+m ≤ T.length/g := (Nat.le_div_iff_mul_le hg).mpr (by rw [Nat.add_mul]; dsimp [n] at hp'; omega)
  have hen : g+n=P.length := by dsimp [n]; omega
  have hs : slice P g (g+n)=slice T (k*g) (k*g+n) := by simpa only [hen] using heq
  have clen (S : List A) : (chunks f S g).length=S.length/g := by simp [chunks]
  have lenP : (slice (chunks f P g) 1 (1+m)).length=m := by simp [slice,clen,m]
  have lenT : (slice (chunks f T g) k (k+m)).length=m := by simp [slice,clen]; omega
  change _ ∧ slice P ((m+1)*g) P.length=slice T ((k+m)*g) (k*g+n)
  constructor
  · apply List.ext_getElem (lenP.trans lenT.symm)
    intro j hj _
    have hjs : j+1 ≤ m := by rw [lenP] at hj; omega
    have e := window P T g (k*g) n hs (j*g) ((j+1)*g)
      (by rw [Nat.add_mul,one_mul]; omega) ((Nat.mul_le_mul_right g hjs).trans hp')
    simp only [slice,List.getElem_take,List.getElem_drop,chunks,List.getElem_map,List.getElem_range]
    apply congrArg f
    convert e using 1 <;> first | rfl | congr 1 <;> ring
  · have e := window P T g (k*g) n hs (m*g) n hp' le_rfl
    rw [hen] at e
    convert e using 1 <;> first | rfl | congr 1 <;> ring

end ExactPatternStream.Proof85CompletenessProof

namespace ExactPatternStream.Proof85CompletenessProof
open ExactPatternStream

theorem chunk_cover {A : Type*} (S : List A) (g : ℕ) :
    (chunks id S g).flatten ++ slice S ((S.length/g)*g) S.length = S := by
  have aux (q : ℕ) : ((List.range q).map (fun j => slice S (j*g) ((j+1)*g))).flatten=S.take (q*g) := by
    induction q with
    | zero => simp
    | succ q ih =>
      rw [List.range_succ,List.map_append,List.flatten_append,ih]
      simp only [List.map_cons,List.map_nil,List.flatten_cons,List.flatten_nil,List.append_nil]
      exact (prefix_split S _ _ (Nat.mul_le_mul_right _ (by omega))).symm
  change ((List.range _).map _).flatten ++ _=_
  simp only [id_eq]
  rw [aux]
  have tail : slice S ((S.length/g)*g) S.length=S.drop ((S.length/g)*g) := List.take_of_length_le (by simp)
  rw [tail,List.take_append_drop]

theorem parent_leaves (F : GroupHash) (i : ℕ) (u v : Label) (c : ℕ) (zs : List (Bool×ParseTree)) :
    (parentNode F i u v c zs).leaves=leavesOf (zs.map Prod.snd) := by
  change ParseTree.leavesChildren zs=_
  induction zs with
  | nil => rfl
  | cons p zs ih => cases p; simp [ParseTree.leavesChildren,leavesOf] at *; exact ih

theorem covered_leaves (F : GroupHash) (i : ℕ) (u v : Label) (c : ℕ) (Z : List (Bool×ParseTree)) :
    let g:=c+2
    leavesOf (chunks (parentNode F i u v c) Z g) ++ leavesOf ((slice Z ((Z.length/g)*g) Z.length).map Prod.snd) =
      leavesOf (Z.map Prod.snd) := by
  let g:=c+2
  let C:=chunks id Z g
  let R:=slice Z ((Z.length/g)*g) Z.length
  have cover : C.flatten++R=Z := chunk_cover Z g
  have he (cs : List (List (Bool×ParseTree))) :
      leavesOf (cs.map (parentNode F i u v c))=leavesOf (cs.flatten.map Prod.snd) := by
    induction cs with
    | nil => rfl
    | cons x xs ih =>
      change (parentNode F i u v c x).leaves ++ leavesOf (xs.map (parentNode F i u v c))=_
      rw [parent_leaves,ih,List.flatten_cons,List.map_append,leaves_append]
  have hmap : chunks (parentNode F i u v c) Z g=C.map (parentNode F i u v c) := by simp [C,chunks,List.map_map]
  change leavesOf (chunks _ Z g) ++ leavesOf (R.map Prod.snd)=_
  rw [hmap,he,← leaves_append,← List.map_append,cover]

theorem grouped_width (F : GroupHash) (i : ℕ) (u v : Label) (c w : ℕ) (Z : List (Bool×ParseTree))
    (hw : ∀ z∈Z, z.2.leaves.length=w) :
    ∀ t∈chunks (parentNode F i u v c) Z (c+2), t.leaves.length=w*(c+2) := by
  intro t ht
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp ht
  simp only [List.mem_range] at hj
  let g:=c+2
  have he : (j+1)*g ≤ Z.length := (Nat.mul_le_mul_right g hj).trans (Nat.div_mul_le_self _ _)
  let G:=slice Z (j*g) ((j+1)*g)
  have hl : G.length=g := by
    simp only [G,slice,List.length_take,List.length_drop]
    rw [Nat.add_mul,one_mul] at *
    omega
  change (parentNode F i u v c G).leaves.length=_
  rw [parent_leaves,leavesOf,flat_length _ _ w]
  · rw [List.length_map,hl,Nat.mul_comm]
  · intro t hm
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hm
    exact hw _ (List.mem_of_mem_drop (List.mem_of_mem_take hz))

end ExactPatternStream.Proof85CompletenessProof

namespace ExactPatternStream.Proof85CompletenessProof
open ExactPatternStream

private theorem trigger_separation {α : Type*} [DecidableEq α]
    {S : List α} {A : List Bool} {u v : α} {c x y : ℕ} (huv : u ≠ v)
    (hx : x ∈ trigOcc S A u c v) (hy : y ∈ trigOcc S A u c v) (hxy : x < y) :
    x + c + 1 ≤ y := by
  simp [trigOcc] at hx hy
  by_contra! h
  obtain ⟨hxl, hxw, _⟩ := hx
  obtain ⟨hyl, hyw, _⟩ := hy
  have h₁ : c < (slice S x (x + c + 1)).length := by simp [slice]; omega
  have he₁ := List.getElem_of_eq hxw h₁
  have hj : x + c - y < c := by omega
  have h₂ : x + c - y < (slice S y (y + c + 1)).length := by simp [slice]; omega
  have he₂ := List.getElem_of_eq hyw h₂
  have hv : S[x + c] = v := by simpa [slice, List.getElem_append] using he₁
  have hu : S[y + (x + c - y)] = u := by simpa [slice, List.getElem_append, hj] using he₂
  have hind : y + (x + c - y) = x + c := by omega
  exact huv (by simpa [hind, hv] using hu.symm)

private theorem slice_len {α : Type*} (S : List α) {p y : ℕ} (hy : y ≤ S.length) :
    (slice S p y).length = y-p := by simp [slice]; omega

private theorem slice_local {α : Type*} (S : List α) {x y p e : ℕ} (hp : x ≤ p)
    (hpe : p ≤ e) (he : e ≤ y) :
    slice (slice S x y) (p-x) (e-x) = slice S p e := by
  simp only [slice, List.drop_take, List.drop_drop, List.take_take]
  rw [show x+(p-x) = p by omega, show min ((e-x)-(p-x)) ((y-x)-(p-x)) = e-p by omega]

private theorem slices_join {α : Type*} (S : List α) {p a e : ℕ} (hp : p ≤ a) (he : a ≤ e) :
    slice S p a ++ slice S a e = slice S p e := by
  unfold slice
  conv_rhs => rw [show e-p = (a-p)+(e-a) by omega, List.take_add, List.drop_drop]
  rw [show p+(a-p) = a by omega]

private theorem take_slice {α : Type*} (S : List α) {p y e : ℕ} (he : y ≤ e) :
    (slice S p e).take (y-p) = slice S p y := by
  simp only [slice, List.take_take]
  congr 1
  omega

private structure Valid {α : Type*} (S : List α) (u v : α) (c p : ℕ) (xs : List ℕ) : Prop where
  sep : xs.Pairwise (fun a b => a+c+1 ≤ b)
  at_pos : ∀ a ∈ xs, p ≤ a ∧ a+c+1 ≤ S.length ∧ slice S a (a+c+1) = List.replicate c u ++ [v]

private theorem valid_tail {α : Type*} {S : List α} {u v : α} {c p a : ℕ} {xs : List ℕ}
    (h : Valid S u v c p (a::xs)) : Valid S u v c (a+c+1) xs :=
  ⟨(List.pairwise_cons.mp h.sep).2, fun z hz =>
    ⟨(List.pairwise_cons.mp h.sep).1 z hz, (h.at_pos z (by simp [hz])).2⟩⟩

private theorem valid_triggers {α : Type*} [DecidableEq α] (S : List α) (A : List Bool)
    (u v : α) (c : ℕ) (hne : u ≠ v) : Valid S u v c 0 (trigOcc S A u c v) := by
  have h : (trigOcc S A u c v).Pairwise (· < ·) := List.pairwise_lt_range.filter _
  refine ⟨h.imp_of_mem (fun hx hy hxy => trigger_separation hne hx hy hxy), ?_⟩
  intro a ha
  simp [trigOcc] at ha
  exact ⟨by omega, by omega, ha.2.1⟩

private def piece {α : Type*} (S : List α) (u v hash : α) (c p a : ℕ) : List α :=
  let X := slice S p a
  X ++ List.replicate c u ++ [v] ++ List.replicate (padCount c X.length) hash

private def marks (n : ℕ) : List Bool := List.replicate (n-1) false ++ [true]

private theorem piece_len {α : Type*} (S : List α) (u v hash : α) (c p a : ℕ) (ha : a ≤ S.length) :
    (piece S u v hash c p a).length = (a-p) + c + 1 + padCount c (a-p) := by
  simp [piece, slice_len S ha]; omega

private theorem marks_len {n : ℕ} (hn : 0 < n) : (marks n).length = n := by simp [marks]; omega

/- Recreate the part of the parse ending at y from just the triggers that finish by y. -/

private theorem loop_lengths {α : Type*} (S : List α) (u v z : α) (c p : ℕ) (xs : List ℕ)
    (hv : Valid S u v c p xs) (hp : p ≤ S.length) :
    let R:=padLoop S u c v z p xs
    R.1.length=S.length-p+padShift c S.length p xs ∧ R.2.length=R.1.length := by
  induction xs generalizing p with
  | nil => simp [padLoop,padShift,slice_len]
  | cons a xs ih =>
    obtain ⟨hpa,he,_⟩ := hv.at_pos a (.head _)
    have hh := ih (a+c+1) (valid_tail hv) he
    let Y:=piece S u v z c p a
    let R:=padLoop S u c v z (a+c+1) xs
    have hy : Y.length=a-p+c+1+padCount c (a-p) := piece_len S u v z c p a (by omega)
    change (Y++R.1).length=_ ∧ (marks Y.length++R.2).length=(Y++R.1).length
    simp only [List.length_append,marks_len (show 0<Y.length by omega),padShift,if_pos he]
    change R.1.length=_ ∧ R.2.length=R.1.length at hh
    omega

theorem pad_sizes {α : Type*} [DecidableEq α] (S : List α) (A : List Bool)
    (u v z : α) (c : ℕ) (hne : u≠v) :
    let R:=pad S A u c v z
    R.1.length=padRho S A u c v S.length ∧ R.2.length=R.1.length+1 := by
  have hh := loop_lengths S u v z c 0 _ (valid_triggers S A u v c hne) (Nat.zero_le _)
  simpa [pad,padRho] using And.intro hh.1 hh.2

private theorem prefix_eq {G : Type*} {a b n j : ℕ} (hj : j≤n)
    (s t : List G) (he : slice s a (a+n)=slice t b (b+n)) :
    slice s a (a+j)=slice t b (b+j) := by
  have h := congrArg (List.take j) he
  simpa [slice,List.take_take,Nat.min_eq_left hj,Nat.min_eq_right hj] using h

theorem relative_rho {α : Type*} [DecidableEq α] (X Y : List α) (A C : List Bool)
    (u v z : α) (c a b n : ℕ) (hne : u≠v) (hc : 0<c) (hzX : z∉X) (hzY : z∉Y)
    (hA : A.length=X.length+1) (hC : C.length=Y.length+1)
    (ha : c+1 ≤ a) (hb : c+1 ≤ b) (haL : a+n ≤ X.length) (hbL : b+n ≤ Y.length)
    (hX : slice X a (a+n)=slice Y b (b+n)) (hB : slice A a (a+n)=slice C b (b+n))
    (hU : slice X (a-c-1) a=List.replicate c u++[v]) (hV : slice Y (b-c-1) b=List.replicate c u++[v])
    (hact : A.getD (a-c-1) false=true) (hact' : C.getD (b-c-1) false=true) :
    ∀ j ≤ n, padRho X A u c v (a+j)-padRho X A u c v a =
      padRho Y C u c v (b+j)-padRho Y C u c v b := by
  intro j hj
  have h := (ExactPatternStream.lemma_4_7 X Y A C u v z c hne hc hzX hzY hA hC
    a (a+j) b (b+j) ha (by omega) (by omega) hb (by omega) (by omega)
    (prefix_eq hj _ _ hX) (prefix_eq hj _ _ hB) hU hV hact hact').1
  have hx := (rho_strict X A u c v).monotone (show a+j ≤ X.length by omega)
  have hy := (rho_strict Y C u c v).monotone (show b+j ≤ Y.length by omega)
  rw [← (pad_sizes X A u v z c hne).1] at hx
  rw [← (pad_sizes Y C u v z c hne).1] at hy
  simpa only [slice_len _ hx,slice_len _ hy] using congrArg List.length h

private theorem shift_at_start (c x : ℕ) (xs : List ℕ) (hx : ∀ z ∈ xs, x ≤ z) :
    padShift c x x xs = 0 := by
  cases xs with
  | nil => rfl
  | cons z zs =>
    have := hx z (by simp)
    simp only [padShift, if_neg (show ¬ z+c+1 ≤ x by omega)]

/- Split just after the chosen active trigger and its padding. The annotation at that
   boundary is true. All padding before it contributes the same additive offset to both ends. -/
private theorem split_at_trigger {α : Type*} (S : List α) (u v hash : α) (c a p y : ℕ)
    (xs : List ℕ) (h : Valid S u v c p xs) (ha : a ∈ xs) (hy : a+c+1 ≤ y) :
    let x := a+c+1
    ∃ (tail : List ℕ) (U : List α) (J : List Bool),
      (∀ z, z ∈ tail ↔ z ∈ xs ∧ x ≤ z) ∧ Valid S u v c x tail ∧
      (padLoop S u c v hash p xs).1 = U ++ (padLoop S u c v hash x tail).1 ∧
      (padLoop S u c v hash p xs).2 = J ++ true :: (padLoop S u c v hash x tail).2 ∧
      U.length = x-p+padShift c x p xs ∧ J.length+1 = U.length ∧
      padShift c y p xs = padShift c x p xs + padShift c y x tail := by
  dsimp only
  induction xs generalizing p with
  | nil => simp at ha
  | cons z zs ih =>
    obtain ⟨hpz, hend, _⟩ := h.at_pos z (by simp)
    let Y := piece S u v hash c p z
    have hlen : Y.length = (z-p)+c+1+padCount c (z-p) := piece_len S u v hash c p z (by omega)
    have hvalid := valid_tail h
    rcases List.mem_cons.mp ha with heq|ha'
    · subst a
      have hzero := shift_at_start c (z+c+1) zs (fun k hk => (hvalid.at_pos k hk).1)
      refine ⟨zs, Y, List.replicate (Y.length-1) false, ?_, hvalid, rfl, ?_, ?_, ?_, ?_⟩
      · intro k
        constructor
        · intro hk
          exact ⟨List.mem_cons_of_mem _ hk, (hvalid.at_pos k hk).1⟩
        · rintro ⟨hk, hle⟩
          rcases List.mem_cons.mp hk with rfl|hk
          · omega
          · exact hk
      · change ((List.replicate (Y.length-1) false ++ [true]) ++ _) = _
        simp [List.append_assoc]
      · simp only [padShift, le_refl, if_true, hzero, Nat.add_zero]; omega
      · simp; omega
      · simp only [padShift, if_pos hy, le_refl, if_true, hzero, Nat.add_zero]
    · have hza : z+c+1 ≤ a := (hvalid.at_pos a ha').1
      obtain ⟨tail,U,J,hm,hv,hu,hj,hlU,hlJ,hshift⟩ := ih (z+c+1) hvalid ha'
      refine ⟨tail, Y++U, marks Y.length ++ J, ?_, hv, ?_, ?_, ?_, ?_, ?_⟩
      · intro k
        rw [hm, List.mem_cons]
        constructor
        · rintro ⟨hk,hle⟩
          exact ⟨Or.inr hk, hle⟩
        · rintro ⟨(rfl|hk),hle⟩
          · omega
          · exact ⟨hk,hle⟩
      · change Y ++ (padLoop S u c v hash (z+c+1) zs).1 = _
        simp only [hu, List.append_assoc]
      · change marks Y.length ++ (padLoop S u c v hash (z+c+1) zs).2 = _
        simp only [hj, List.append_assoc]
      · simp only [List.length_append, padShift, if_pos (show z+c+1 ≤ a+c+1 by omega)]
        omega
      · rw [List.length_append, marks_len (by omega), List.length_append]; omega
      · simp only [padShift, if_pos (show z+c+1 ≤ y by omega), if_pos (show z+c+1 ≤ a+c+1 by omega)]
        omega


private theorem piece_dvd (c x : ℕ) : c+2 ∣ x+c+1+padCount c x := by
  have h := Int.dvd_emod_sub_self (x:=1-(x:ℤ)) (m:=(c:ℤ)+2)
  have hnon := Int.emod_nonneg (1-(x:ℤ)) (show (c:ℤ)+2≠0 by omega)
  have he : (padCount c x:ℤ)= (1-(x:ℤ))%((c:ℤ)+2) := Int.toNat_of_nonneg hnon
  have h' := dvd_add (dvd_refl ((c:ℤ)+2)) h
  have hh : (c:ℤ)+2 ∣ (x:ℤ)+c+1+(padCount c x:ℤ)  := by
    rw [he,show (x:ℤ)+c+1+((1-(x:ℤ))%((c:ℤ)+2)) =
      ((c:ℤ)+2)+(((1-(x:ℤ))%((c:ℤ)+2))-(1-(x:ℤ))) by ring]
    exact h'
  exact_mod_cast hh

private theorem trigger_dvd_aux {α : Type*} (S : List α) (u v : α) (c p a : ℕ)
    (xs : List ℕ) (hv : Valid S u v c p xs) (ha : a∈xs) :
    c+2 ∣ a+c+1-p+padShift c (a+c+1) p xs := by
  induction xs generalizing p with
  | nil => simp at ha
  | cons z zs ih =>
    obtain ⟨hpz,_,_⟩ := hv.at_pos z (.head _)
    have hval := valid_tail hv
    rcases List.mem_cons.mp ha with rfl|hz
    · rw [padShift,if_pos le_rfl,shift_at_start _ _ _ (fun k hk => (hval.at_pos k hk).1)]
      convert piece_dvd c (a-p) using 1 <;> omega
    · have hza := (hval.at_pos a hz).1
      have hi := ih _ hval hz
      rw [padShift,if_pos (by omega)]
      have eqn : a+c+1-p+(padCount c (z-p)+padShift c (a+c+1) (z+c+1) zs) =
          (z-p+c+1+padCount c (z-p)) + (a+c+1-(z+c+1)+padShift c (a+c+1) (z+c+1) zs) := by omega
      rw [eqn]; exact dvd_add (piece_dvd c (z-p)) hi

theorem trigger_boundary {α : Type*} [DecidableEq α] (S : List α) (A : List Bool)
    (u v z : α) (c a : ℕ) (hne : u≠v) (ha : a∈trigOcc S A u c v) :
    let e := padRho S A u c v (a+c+1)
    c+2 ∣ e ∧ (pad S A u c v z).2.getD e false=true := by
  have hv := valid_triggers S A u v c hne
  have hdiv := trigger_dvd_aux S u v c 0 a _ hv ha
  obtain ⟨tail,U,J,_,_,_,hJ,hUlen,hJlen,_⟩ := split_at_trigger S u v z c a 0 (a+c+1) _ hv ha le_rfl
  have hlen : padRho S A u c v (a+c+1)=(false::J).length := by
    simp only [padRho,List.length_cons] ; omega
  refine ⟨by simpa [padRho] using hdiv,?_⟩
  unfold pad
  dsimp only
  rw [hJ,hlen]
  change ((false::J) ++ true::_).getD (false::J).length false=true
  simp [List.getD_eq_getElem?_getD]


private theorem piece_original {α : Type*} (S : List α) (u v z : α) (c p a : ℕ)
    (hp : p≤a) (hend : a+c+1≤S.length) (word : slice S a (a+c+1)=List.replicate c u++[v]) :
    piece S u v z c p a=slice S p (a+c+1)++List.replicate (padCount c (a-p)) z := by
  dsimp only [piece]
  rw [slice_len S (by omega : a≤S.length),←slices_join S hp (show a≤a+c+1 by omega),word]
  simp [List.append_assoc]

private theorem loop_copy {α : Type*} (S : List α) (u v z : α) (c p : ℕ) (xs : List ℕ)
    (hv : Valid S u v c p xs) (k : ℕ) (hp : p≤k) (hk : k<S.length) :
    (padLoop S u c v z p xs).1.getD (k-p+padShift c k p xs) z = S.getD k z := by
  induction xs generalizing p with
  | nil =>
    have hidx : k-p<(slice S p S.length).length := by simp [slice]; omega
    simpa [padLoop,padShift,slice,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hk,
      show k-p<S.length-p by omega,show p+(k-p)=k by omega]
  | cons a xs ih =>
    obtain ⟨hpa,hen,hw⟩:=hv.at_pos a (by simp)
    let e:=a+c+1
    let Y:=piece S u v z c p a
    let R:= (padLoop S u c v z e xs).1
    have hs : Y=slice S p e++List.replicate (padCount c (a-p)) z := piece_original S u v z c p a hpa hen hw
    have hl : Y.length=e-p+padCount c (a-p) := by rw [hs,List.length_append,slice_len S hen,List.length_replicate]
    change (Y++R).getD (k-p+padShift c k p (a::xs)) z=_
    by_cases hek : e≤k
    · rw [padShift,if_pos hek]
      have hpos : k-p+(padCount c (a-p)+padShift c k e xs)=Y.length+(k-e+padShift c k e xs) := by
        dsimp [e] at *; omega
      rw [hpos]
      simpa [List.getD_eq_getElem?_getD,List.getElem?_append_right] using ih e (valid_tail hv) hek
    · rw [padShift,if_neg hek,Nat.add_zero,hs,List.append_assoc]
      have hi : k-p<(slice S p e).length := by rw [slice_len S hen]; dsimp [e] at *; omega
      simp only [List.getD_eq_getElem?_getD]
      rw [List.getElem?_append_left hi,List.getElem?_eq_getElem hi,List.getElem?_eq_getElem hk]
      simp [slice,show p+(k-p)=k by omega]

private theorem loop_erase {α : Type*} [DecidableEq α] (S : List α) (u v z : α) (c p : ℕ) (xs : List ℕ)
    (hv : Valid S u v c p xs) :
    erase (padLoop S u c v z p xs).1 z=erase (slice S p S.length) z := by
  induction xs generalizing p with
  | nil => rfl
  | cons a xs ih =>
    obtain ⟨hpa,hen,hw⟩:=hv.at_pos a (by simp)
    change erase (piece S u v z c p a++_) z=_
    rw [piece_original S u v z c p a hpa hen hw,←slices_join S (show p≤a+c+1 by omega) hen]
    have hh:=ih (a+c+1) (valid_tail hv)
    simpa [erase,List.filter_append,List.filter_replicate] using congrArg (erase (slice S p (a+c+1)) z ++ ·) hh

theorem copied_symbol {α : Type*} [DecidableEq α] (S : List α) (A : List Bool) (u v z : α)
    (c k : ℕ) (hne : u≠v) (hk : k<S.length) :
    (pad S A u c v z).1.getD (padRho S A u c v k) z=S.getD k z := by
  simpa only [pad,padRho,Nat.sub_zero] using loop_copy S u v z c 0 _ (valid_triggers S A u v c hne) k (Nat.zero_le _) hk

theorem unpad_symbols {α : Type*} [DecidableEq α] (S : List α) (A : List Bool) (u v z : α)
    (c : ℕ) (hne : u≠v) (hz : z∉S) : erase (pad S A u c v z).1 z=S := by
  have hs : erase S z=S := List.filter_eq_self.mpr (fun y hy => by simpa using (show y≠z by rintro rfl; contradiction))
  simpa [pad,slice,hs] using loop_erase S u v z c 0 _ (valid_triggers S A u v c hne)

end ExactPatternStream.Proof85CompletenessProof

namespace ExactPatternStream.Proof85CompletenessProof
open ExactPatternStream

def nodeAnn : ParseTree → Bool
  | .base _ a => a
  | .padding _ _ => false
  | .node _ a _ => a

structure Shape (w : ℕ) (S : List ParseTree) (A : List Bool) (stack : List ParseTree) : Prop where
  annotationSize : A.length=S.length+1
  annotated : ∀ j (hj : j<S.length), A.getD j false=nodeAnn S[j]
  noMarkers : ∀ i, Label.marker i∉labels S
  width : ∀ t∈S, t.leaves.length=w
  remainder : (leavesOf stack).length<w

def paddedNodes (S : List ParseTree) (A : List Bool) (i w : ℕ) (u : Label) (c : ℕ) (v : Label) :=
  expand S (padRho (labels S) A u c v) (.padding i w)
def paddedBits (S : List ParseTree) (A : List Bool) (i : ℕ) (u : Label) (c : ℕ) (v : Label) :=
  (pad (labels S) A u c v (.marker i)).2
def payload (S : List ParseTree) (A : List Bool) (i w : ℕ) (u : Label) (c : ℕ) (v : Label) :=
  (paddedBits S A i u c v).zip (paddedNodes S A i w u c v)
def groupedBits (C : List Bool) (q g : ℕ) := (List.range (q+1)).map (fun j => C.getD (j*g) false)
def tailNodes (Z : List (Bool×ParseTree)) (g : ℕ) :=
  (slice Z ((Z.length/g)*g) Z.length).map Prod.snd

theorem payload_spec (S : List ParseTree) (A : List Bool) (i w : ℕ) (u : Label) (c : ℕ) (v : Label)
    (hne : u≠v) :
    let H:=paddedNodes S A i w u c v
    let C:=paddedBits S A i u c v
    let Z:=payload S A i w u c v
    C.length=H.length+1 ∧ Z.length=H.length ∧ Z.map Prod.snd=H := by
  let H:=paddedNodes S A i w u c v
  let C:=paddedBits S A i u c v
  have hz := pad_sizes (labels S) A u v (.marker i) c hne
  have hh : C.length=H.length+1 := by
    change (pad _ _ _ _ _ _).2.length=(expand S _ _).length+1
    rw [hz.2,hz.1]; simp [expand,labels]
  refine ⟨hh,?_,?_⟩
  · change (C.zip H).length=H.length; simp [hh]
  · change (C.zip H).map Prod.snd=H
    simp [List.map_snd_zip,hh]

theorem groups_shape (F : GroupHash) (i w : ℕ) (u : Label) (c : ℕ) (v : Label)
    (S : List ParseTree) (A : List Bool) (stack : List ParseTree) (hne : u≠v) (h : Shape w S A stack) :
    let G:=padGroup F i w u c v S A
    Shape (w*(c+2)) G.2.2.2.2.1 G.2.2.2.2.2.1 (G.2.2.2.2.2.2++stack) := by
  let H:=paddedNodes S A i w u c v
  let C:=paddedBits S A i u c v
  let Z:=payload S A i w u c v
  let g:=c+2
  let q:=Z.length/g
  let R:=tailNodes Z g
  let par:=parentNode F i u v c
  have hwH : ∀ t∈H, t.leaves.length=w := expanded_width S _ i w h.width
  obtain ⟨hC,hZ,_⟩ := payload_spec S A i w u c v hne
  change C.length=H.length+1 at hC
  change Z.length=H.length at hZ
  have hwZ : ∀ z∈Z, z.2.leaves.length=w := fun z hz => hwH _ (List.of_mem_zip hz).2
  change Shape (w*g) (chunks par Z g) (groupedBits C q g) (R++stack)
  constructor
  · simp [chunks,groupedBits,q]
  · intro j hj
    have hj' : j<q := by simpa [chunks,q] using hj
    have he : (j+1)*g ≤ Z.length := (Nat.mul_le_mul_right g hj').trans (Nat.div_mul_le_self _ _)
    have hg : 0<g := by dsimp [g]; omega
    have hstart : j*g<Z.length := by rw [Nat.add_mul,one_mul] at he; omega
    have hs : (slice Z (j*g) ((j+1)*g)).head?=some Z[j*g] := by
      simp [slice,Nat.add_mul,List.head?_take,List.head?_drop,hg.ne',List.getElem?_eq_getElem hstart]
    have hget : (groupedBits C q g).getD j false=C.getD (j*g) false := by
      simp [groupedBits,List.getD_eq_getElem?_getD,show j<q+1 by omega]
    rw [hget]
    simp only [chunks,List.getElem_map,List.getElem_range,par,parentNode,nodeAnn,hs,Option.map_some,Option.getD_some]
    have hpos : j*g<C.length := by omega
    simp [Z,payload,C,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hpos]
  · intro j hj
    obtain ⟨t,hh,he⟩ := List.mem_map.mp hj
    obtain ⟨z,_,rfl⟩ := List.mem_map.mp hh
    simp [par,parentNode,ParseTree.label] at he
  · exact grouped_width F i u v c w Z hwZ
  · have hlen : R.length=Z.length%g := by
      simp [R,tailNodes,slice,Nat.mod_eq_sub_div_mul]
    have hwr : (leavesOf R).length=R.length*w := flat_length _ _ _ (by
      intro t ht
      obtain ⟨z,hz,rfl⟩ := List.mem_map.mp ht
      exact hwZ _ (List.mem_of_mem_drop (List.mem_of_mem_take hz)))
    rw [leaves_append,List.length_append,hwr,hlen,Nat.mul_comm w g]
    have hmod := Nat.mod_lt Z.length (show 0<g by dsimp [g]; omega)
    have lim := Nat.mul_le_mul_right w hmod
    rw [Nat.succ_mul] at lim
    have ht := h.remainder
    omega

end ExactPatternStream.Proof85CompletenessProof

namespace ExactPatternStream.Proof85ResidualProof
open ExactPatternStream

/- The group-product and padding estimates below are from the checked proof of Lemma 4.16.
The public statement of that lemma quantifies its constant existentially. Here the residual
probability estimate uses the explicit polynomial bound from that proof. -/
/- A trigger ends in v. A second trigger starting inside it would put u at
   that same position. This is Observation 4.2 in the paper. -/
private theorem trigger_separation {α : Type*} [DecidableEq α]
    {S : List α} {A : List Bool} {u v : α} {c x y : ℕ} (huv : u ≠ v)
    (hx : x ∈ trigOcc S A u c v) (hy : y ∈ trigOcc S A u c v) (hxy : x < y) :
    x + c + 1  ≤  y := by
  simp [trigOcc] at hx hy
  by_contra! h
  obtain ⟨hxl, hxw, _⟩ := hx
  obtain ⟨hyl, hyw, _⟩ := hy
  have h₁ : c < (slice S x (x + c + 1)).length := by simp [slice]; omega
  have he₁ := List.getElem_of_eq hxw h₁
  have hj : x + c - y < c := by omega
  have h₂ : x + c - y < (slice S y (y + c + 1)).length := by simp [slice]; omega
  have he₂ := List.getElem_of_eq hyw h₂
  have hv : S[x + c] = v := by simpa [slice, List.getElem_append] using he₁
  have hu : S[y + (x + c - y)] = u := by simpa [slice, List.getElem_append, hj] using he₂
  have hind : y + (x + c - y) = x + c := by omega
  exact huv (by simpa [hind, hv] using hu.symm)

private theorem padCount_le (c d : ℕ) : padCount c d  ≤  c + 1 := by
  unfold padCount
  have ht := Int.emod_lt_of_pos (1 - (d : ℤ)) (show (0 : ℤ) < c + 2 by omega)
  omega

private theorem shift_le (c n prev : ℕ) (xs : List ℕ)
    (hs : xs.Pairwise (fun a b => a + c + 1  ≤  b))
    (hb : ∀ x ∈ xs, prev  ≤  x ∧ x + c + 1  ≤  n) : padShift c n prev xs  ≤  n - prev := by
  induction xs generalizing prev with
  | nil => simp [padShift]
  | cons x xs ih =>
    obtain ⟨hprev, hn⟩ := hb x (by simp)
    have hrec := ih (x + c + 1) (List.pairwise_cons.mp hs).2
      (fun y hy => ⟨(List.pairwise_cons.mp hs).1 y hy, (hb y (by simp [hy])).2⟩)
    simp [padShift, hn]
    have := padCount_le c (x - prev)
    omega

private theorem padRho_end_le {α : Type*} [DecidableEq α]
    (S : List α) (A : List Bool) (u : α) (c : ℕ) (v : α) (huv : u ≠ v) :
    padRho S A u c v S.length  ≤  2 * S.length := by
  let xs := trigOcc S A u c v
  have hinc : xs.Pairwise (· < ·) := List.pairwise_lt_range.filter _
  have hsep : xs.Pairwise (fun a b => a + c + 1  ≤  b) :=
    hinc.imp_of_mem fun h₁ h₂ hlt => trigger_separation huv h₁ h₂ hlt
  have h := shift_le c S.length 0 xs hsep (by
    intro x hx
    have := (List.mem_filter.mp hx).1
    simp only [List.mem_range] at this
    omega)
  simp only [Nat.sub_zero] at h
  change S.length + padShift c S.length 0 xs  ≤  2 * S.length
  omega

/- Read off the run starting at the second label. Its maximality guarantees
   that the next label differs, so it is a valid trigger. -/
private theorem run_boundary (xs : List Label) (u : Label)
    (h : (xs.takeWhile (· = u)).length < xs.length) :
    xs.getD (xs.takeWhile (· = u)).length default ≠ u := by
  induction xs with
  | nil => simp at h
  | cons a xs ih =>
    by_cases ha : a = u
    · simpa [List.takeWhile_cons, ha, List.getD] using ih (by simpa [List.takeWhile_cons, ha] using h)
    · simp [List.takeWhile_cons, ha, List.getD]

theorem trigger_parameters (ls : List Label) (h₁ : ls.length ≠ 1)
    (hstop : runLength ls (ls.getD 1 default) ≠ ls.length - 1) :
    let u := ls.getD 1 default
    let c := runLength ls u
    1  ≤  c ∧ c + 2  ≤  ls.length ∧ u ≠ ls.getD (c + 1) default := by
  cases ls with
  | nil => simp [runLength] at hstop
  | cons a xs =>
    cases xs with
    | nil => simp at h₁
    | cons u ys =>
      let c := ((u :: ys).takeWhile (· = u)).length
      have hc : c  ≤  (u :: ys).length := (List.takeWhile_sublist ..).length_le
      have hc' : c ≠ (u :: ys).length := by simpa [c, runLength, List.getD] using hstop
      have hc'' : c < (u :: ys).length := by omega
      have hu := run_boundary (u :: ys) u hc''
      change 1  ≤  c ∧ c + 2  ≤  ys.length + 1 + 1 ∧ u ≠ (u :: ys).getD c default
      exact ⟨by simp [c], by simpa using Nat.add_le_add_right hc'' 1, Ne.symm hu⟩

/- The number of parents times the group size is at most the padded length,
   even when the annotation array is shorter than the list of expanded nodes. -/
theorem parent_length (F : GroupHash) (i w : ℕ) (u : Label) (c : ℕ) (v : Label)
    (S : List ParseTree) (A : List Bool) (huv : u ≠ v) :
    (c + 2) * (padGroup F i w u c v S A).2.2.2.2.1.length  ≤  2 * S.length := by
  let r := pad (labels S) A u c v (Label.marker i)
  let ρ := padRho (labels S) A u c v
  let hatS := expand S ρ (ParseTree.padding i w)
  change (c + 2) * ((List.range ((r.2.zip hatS).length / (c + 2))).map _).length  ≤  _
  rw [List.length_map, List.length_range]
  have hzip : (r.2.zip hatS).length  ≤  hatS.length := by simp
  have hlen : hatS.length = ρ S.length := by simp [hatS, expand]
  have hρ := padRho_end_le (labels S) A u c v huv
  simp only [labels, List.length_map] at hρ
  calc
    _  ≤  (r.2.zip hatS).length := Nat.mul_div_le _ _
    _  ≤  hatS.length := hzip
    _ = ρ S.length := hlen
    _  ≤  2 * S.length := hρ

/- If g ≥ 3 and g q  ≤  2 p, then g q³  ≤  p³ since 8  ≤  g².
   This makes the cubic potential telescope without an estimate for h. -/
private theorem cubic_step (g p q : ℕ) (hg : 3  ≤  g) (hgp : g  ≤  p) (hq : g * q  ≤  2 * p) :
    g * (max 1 q) ^ 3  ≤  (max 1 p) ^ 3 := by
  have hm : g * max 1 q  ≤  2 * max 1 p := by
    rcases le_total q 1 with h|h
    · rw [max_eq_left h, Nat.mul_one]; omega
    · rw [max_eq_right h]; omega
  have hc := Nat.pow_le_pow_left hm 3
  have hg₂ : 8  ≤  g ^ 2 := by nlinarith [Nat.mul_le_mul hg hg]
  apply Nat.le_of_mul_le_mul_left (c := g ^ 2) _ (by positivity)
  calc
    g ^ 2 * (g * max 1 q ^ 3) = (g * max 1 q) ^ 3 := by ring
    _  ≤  (2 * max 1 p) ^ 3 := hc
    _ = 8 * max 1 p ^ 3 := by ring
    _  ≤  g ^ 2 * max 1 p ^ 3 := Nat.mul_le_mul_right _ hg₂

private def groupProduct (B : List Level) : ℕ :=
  ∏ j ∈ Finset.range (topIndex B), ((lvl B j).c + 2)

private theorem groupProduct_single (l : Level) : groupProduct [l] = 1 := by
  simp [groupProduct, topIndex]

private theorem groupProduct_cons (l : Level) (B : List Level) (h : B ≠ []) :
    groupProduct (l :: B) = (l.c + 2) * groupProduct B := by
  cases B with
  | nil => contradiction
  | cons b bs =>
    simp only [groupProduct, topIndex, List.length_cons, Nat.add_one_sub_one]
    rw [Finset.prod_range_succ']
    simp [lvl, List.getD, mul_comm]

theorem buildFrom_ne_nil (F : GroupHash) (fuel i w : ℕ) (P : List ParseTree)
    (AP : List Bool) (T : List ParseTree) (AT : List Bool) (RP RT sP sT : List ParseTree) :
    buildFrom F fuel i w P AP T AT RP RT sP sT ≠ [] := by
  cases fuel with
  | zero => simp [buildFrom]
  | succ fuel => simp only [buildFrom]; split_ifs <;> exact List.cons_ne_nil _ _

private theorem groupProduct_bound (F : GroupHash) (fuel i w : ℕ) (P : List ParseTree)
    (AP : List Bool) (T : List ParseTree) (AT : List Bool) (RP RT sP sT : List ParseTree) :
    groupProduct (buildFrom F fuel i w P AP T AT RP RT sP sT)  ≤  (max 1 P.length) ^ 3 := by
  induction fuel generalizing i w P AP T AT RP RT sP sT with
  | zero => simp only [buildFrom, groupProduct_single]; apply Nat.one_le_pow; omega
  | succ fuel ih =>
    rw [buildFrom]
    dsimp only
    split
    · rw [groupProduct_single]; apply Nat.one_le_pow; omega
    rename_i h₁
    split
    · rw [groupProduct_single]; apply Nat.one_le_pow; omega
    rename_i h₂
    rw [groupProduct_cons _ _ (by apply buildFrom_ne_nil)]
    obtain ⟨hc, hgp, huv⟩ := trigger_parameters (labels P) h₁ h₂
    simp only [labels, List.length_map] at hgp
    apply le_trans (Nat.mul_le_mul_left _ (ih ..))
    apply cubic_step _ _ _ (Nat.add_le_add_right hc 2) hgp
    exact parent_length _ _ _ _ _ _ _ _ huv


theorem group_sizes_product (F : GroupHash) (P T : List ℕ) :
    let B := build F P T
    (∏ i ∈ Finset.range (topIndex B), ((lvl B i).c+2)) ≤ (P.length+1)^3 := by
  have hb := groupProduct_bound F (P.length+2) 0 1
    (.base Leaf.guard false :: P.map (fun a => ParseTree.base (.sym a) true))
    (false :: List.replicate (P.length+1) true) (T.map (fun a => ParseTree.base (.sym a) true))
    (List.replicate (T.length+1) true) [] [] [] []
  simpa [groupProduct,build,Nat.max_eq_right] using hb

theorem height_pow (F : GroupHash) (P T : List ℕ) :
    2 ^ topIndex (build F P T)  ≤  (P.length+1)^3 := by
  let B := build F P T
  have lo : 2^topIndex B  ≤  groupProduct B := by
    calc
      _ = ∏ _i ∈ Finset.range (topIndex B), (2:ℕ) := by simp
      _  ≤  _ := Finset.prod_le_prod' (fun i _ => show 2 ≤ (lvl B i).c+2 by omega)
  have hb := groupProduct_bound F (P.length+2) 0 1
    (.base Leaf.guard false :: P.map (fun a => ParseTree.base (.sym a) true))
    (false :: List.replicate (P.length+1) true) (T.map (fun a => ParseTree.base (.sym a) true))
    (List.replicate (T.length+1) true) [] [] [] []
  exact lo.trans (by simpa [B,build,Nat.max_eq_right] using hb)

private theorem text_nodes_aux (F : GroupHash) (fuel i w : ℕ) (P : List ParseTree) (AP : List Bool)
    (T : List ParseTree) (AT : List Bool) (RP RT sP sT : List ParseTree) :
    ∀ j, let B := buildFrom F fuel i w P AP T AT RP RT sP sT
      j<B.length → (lvl B j).T.length ≤ T.length := by
  intro j
  dsimp only
  induction fuel generalizing j i w P AP T AT RP RT sP sT with
  | zero =>
    intro hj
    have hj' : j=0 := by simpa [buildFrom] using hj
    subst j
    exact le_rfl
  | succ f ih =>
    rw [buildFrom]
    dsimp only
    split_ifs with h₁ h₂
    · intro hj
      have he : j=0 := by simpa using hj
      subst j
      exact le_rfl
    · intro hj
      have he : j=0 := by simpa using hj
      subst j
      exact le_rfl
    · cases j with
      | zero => intro; exact le_rfl
      | succ j =>
        intro h
        simp only [List.length_cons,Nat.add_lt_add_iff_right] at h
        have hh := ih _ _ _ _ _ _ _ _ _ _ j h
        apply hh.trans
        obtain ⟨_,_,huv⟩ := trigger_parameters (labels P) h₁ h₂
        have hh' := parent_length F i w _ (runLength (labels P) ((labels P).getD 1 default)) _ T AT huv
        nlinarith

theorem text_nodes (F : GroupHash) (P T : List ℕ) :
    let B := build F P T
    (lvl B (topIndex B)).T.length  ≤  T.length := by
  let B := build F P T
  have hB : B ≠ [] := by dsimp [B,build]; apply buildFrom_ne_nil
  have h : topIndex B<B.length := by
    have := List.length_pos_iff.mpr hB
    dsimp [topIndex]; omega
  simpa [B,build] using text_nodes_aux F (P.length+2) 0 1
    (.base Leaf.guard false :: P.map (fun a => ParseTree.base (.sym a) true))
    (false :: List.replicate (P.length+1) true) (T.map (fun a => ParseTree.base (.sym a) true))
    (List.replicate (T.length+1) true) [] [] [] [] (topIndex B) h

end ExactPatternStream.Proof85ResidualProof

namespace ExactPatternStream.Proof85CompletenessProof
open ExactPatternStream

private theorem run_prefix (s : List Label) (u : Label) :
    s.take (s.takeWhile (· = u)).length=List.replicate (s.takeWhile (· = u)).length u := by
  induction s with
  | nil => rfl
  | cons a s ih =>
    by_cases he : a=u
    · subst a; simp [List.takeWhile_cons,List.replicate_succ,ih]
    · simp [List.takeWhile_cons,he]

theorem run_word (s : List Label) (u : Label) (c : ℕ) (hc : runLength s u=c) (hv : c+2 ≤ s.length) :
    slice s 1 (c+2)=List.replicate c u++[s.getD (c+1) default] := by
  let X:=s.drop 1
  have hp := run_prefix X u
  have hx : (X.takeWhile (·=u)).length=c := hc
  rw [hx] at hp
  have h : c<X.length := by simp [X]; omega
  change X.take (c+2-1)=_
  rw [show c+2-1=c+1 by omega,List.take_succ_eq_append_getElem h,hp]
  simp [X,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem (show c+1<s.length by omega),Nat.add_comm]

theorem first_trigger_image (S : List Label) (A : List Bool) (u v : Label) (c : ℕ)
    (ha : 1∈trigOcc S A u c v) (h0 : A.getD 0 false=false) :
    padRho S A u c v (c+2)=c+2 := by
  let U:=trigOcc S A u c v
  have hsort : U.Pairwise (·<·) := List.pairwise_lt_range.filter _
  have hzero : 0∉U := by
    intro hz
    have h := (of_decide_eq_true (List.mem_filter.mp hz).2).2
    change A.getD 0 false=true at h
    rw [h0] at h
    contradiction
  change 1∈U at ha
  unfold padRho
  change c+2+padShift c (c+2) 0 U=_
  cases he : U with
  | nil => rw [he] at ha; simp at ha
  | cons x xs =>
    rw [he] at ha hsort hzero
    have h1 : x=1 := by
      rcases List.mem_cons.mp ha with h|h
      · omega
      · have := (List.pairwise_cons.mp hsort).1 _ h
        have hx : x≠0 := by rintro rfl; exact hzero (.head _)
        omega
    subst x
    have hb : ∀ z∈xs, 1<z := (List.pairwise_cons.mp hsort).1
    have hz : padShift c (c+2) (1+c+1) xs=0 := by
      cases xs with
      | nil => rfl
      | cons y ys =>
        have hy := hb y (.head _)
        simp [padShift,show ¬y+c+1 ≤ c+2 by omega]
    simp [padShift,show 1+c+1 ≤ c+2 by omega,hz,padCount]

theorem trigger_of_match (P T : List Label) (A C : List Bool) (u v : Label) (c x : ℕ)
    (hword : slice P 1 (c+2)=List.replicate c u++[v]) (hg : c+2 ≤ P.length)
    (ha : A.getD 1 false=true) (ht : C.getD x false=true)
    (hx : x+(P.length-1) ≤ T.length)
    (he : slice P 1 P.length=slice T x (x+(P.length-1))) :
    1∈trigOcc P A u c v ∧ x∈trigOcc T C u c v := by
  have h := congrArg (List.take (c+1)) he
  have hp : c+1 ≤ P.length-1 := by omega
  have hh : slice T x (x+c+1)=slice P 1 (c+2) := by
    simpa [slice,List.take_take,Nat.min_eq_left hp,Nat.min_eq_right hp,Nat.add_assoc] using h.symm
  simp only [trigOcc,List.mem_filter,List.mem_range,decide_eq_true_eq]
  refine ⟨⟨by omega,?_,ha⟩,⟨by omega,hh.trans hword,ht⟩⟩
  simpa [show 1+c+1=c+2 by omega] using hword

end ExactPatternStream.Proof85CompletenessProof

namespace ExactPatternStream.Proof85SoundProof
open ExactPatternStream Proof85CompletenessProof Proof85ResidualProof

def forestWeight (S : List ParseTree) := wt (leavesOf S)

theorem wt_add (L R : List Leaf) : wt (L++R)=wt L+wt R := by simp [wt]

theorem forest_append (S T : List ParseTree) : forestWeight (S++T)=forestWeight S+forestWeight T := by
  rw [forestWeight,leaves_append,wt_add]; rfl

private theorem wt_erase (S : List Leaf) : wt (erase S .hash)=wt S := by
  induction S with
  | nil => rfl
  | cons a s ih => cases a <;> simpa [wt,erase,List.filter_cons] using ih

private theorem first_chunk (F : GroupHash) (i c : ℕ) (u v : Label) (Z : List (Bool×ParseTree))
    (h : c+2≤Z.length) :
    leavesOf ((chunks (parentNode F i u v c) Z (c+2)).take 1)=leavesOf ((Z.take (c+2)).map Prod.snd) := by
  let f:=parentNode F i u v c
  have hq : 1≤Z.length/(c+2) := (Nat.le_div_iff_mul_le (by omega)).mpr (by simpa using h)
  have e : (List.range (Z.length/(c+2))).take 1=[0] := by
    apply List.ext_getElem (by simp; omega)
    intro j hj _
    simp at hj
    have hj0 : j=0 := by omega
    subst j; simp
  change leavesOf ((List.map _ (List.range (Z.length/(c+2)))).take 1)=_
  rw [← List.map_take,e]
  simpa [leavesOf,slice] using parent_leaves F i u v c (Z.take (c+2))

/-- The unconsumed pattern weight lost in a grouping step equals the trigger's raw weight. -/
theorem grouping_weight (F : GroupHash) (i w c : ℕ) (u v : Label) (P : List ParseTree)
    (A : List Bool) (stack : List ParseTree) (hne : u≠v) (hg : c+2≤P.length)
    (hfirst : padRho (labels P) A u c v (c+2)=c+2) :
    let G:=padGroup F i w u c v P A
    forestWeight (G.2.2.2.2.1.drop 1 ++ (G.2.2.2.2.2.2++stack)) +
      forestWeight (slice P 1 (c+2)) =forestWeight (P.drop 1++stack) := by
  let g:=c+2
  let r:=padRho (labels P) A u c v
  let H:=paddedNodes P A i w u c v
  let Z:=payload P A i w u c v
  let Q:=chunks (parentNode F i u v c) Z g
  let R:=tailNodes Z g
  have hr : StrictMono r := rho_strict ..
  have h0 : r 0=0 := by unfold r padRho; cases trigOcc (labels P) A u c v <;> simp [padShift]
  have hz := (payload_spec P A i w u c v hne).2.2
  change Z.map Prod.snd=H at hz
  change r g=g at hfirst
  have hh : H.length=r P.length := by simp [H,paddedNodes,expand,r]
  have hlen : g≤Z.length := by
    have := hr.monotone hg
    rw [hfirst,←hh,←hz,List.length_map] at this; exact this
  have weightPrefix (j : ℕ) (hj : j≤P.length) :
      forestWeight (H.take (r j))=forestWeight (P.take j) := by
    have he:=erased_prefix P r hr h0 i w j hj
    simpa only [forestWeight,wt_erase,H,paddedNodes,r] using congrArg wt he
  have whole : forestWeight H=forestWeight P := by simpa [←hh] using weightPrefix P.length le_rfl
  have first:=first_chunk F i c u v Z hlen
  change leavesOf (Q.take 1)=leavesOf ((Z.take g).map Prod.snd) at first
  rw [List.map_take,hz] at first
  have headWeight : forestWeight (Q.take 1)=forestWeight (P.take g) := by
    change wt (leavesOf (Q.take 1))=_
    rw [first]
    have e:=weightPrefix g hg
    rw [hfirst] at e; exact e
  have allW : forestWeight Q+forestWeight R=forestWeight P := by
    have e:=covered_leaves F i u v c Z
    change leavesOf Q++leavesOf R=leavesOf (Z.map Prod.snd) at e
    rw [hz] at e
    exact (show forestWeight Q+forestWeight R=forestWeight H by simpa [forestWeight,wt_add] using congrArg wt e).trans whole
  have split (S : List ParseTree) : forestWeight (S.take 1)+forestWeight (S.drop 1)=forestWeight S := by
    rw [←forest_append,List.take_append_drop]
  have hpref : forestWeight (P.take g)=forestWeight (P.take 1)+forestWeight (slice P 1 g) := by
    rw [prefix_split P 1 g (by dsimp [g]; omega),forest_append]
  change forestWeight (Q.drop 1++(R++stack))+forestWeight (slice P 1 g)=forestWeight (P.drop 1++stack)
  rw [forest_append,forest_append,forest_append]
  have := split Q
  have := split P
  omega

end ExactPatternStream.Proof85SoundProof

namespace ExactPatternStream.Proof85SoundProof
open ExactPatternStream Proof85CompletenessProof Proof85ResidualProof

theorem pattern_boundary (F : GroupHash) (i w : ℕ) (P : List ParseTree) (A : List Bool)
    (h0 : A.getD 0 false=false) (h1 : A.getD 1 false=true)
    (hl : (labels P).length ≠ 1)
    (hs : runLength (labels P) ((labels P).getD 1 default) ≠ (labels P).length-1) :
    let u:=(labels P).getD 1 default
    let c:=runLength (labels P) u
    let v:=(labels P).getD (c+1) default
    let G:=padGroup F i w u c v P A
    u≠v ∧ c+2≤P.length ∧ padRho (labels P) A u c v (c+2)=c+2 ∧
      G.2.2.2.2.2.1.getD 0 false=false ∧ G.2.2.2.2.2.1.getD 1 false=true := by
  let ls:=labels P
  let u:=ls.getD 1 default
  let c:=runLength ls u
  let v:=ls.getD (c+1) default
  let g:=c+2
  let p:=padGroup F i w u c v P A
  let Z:=payload P A i w u c v
  let D:=paddedBits P A i u c v
  obtain ⟨hc,hg,huv⟩ := trigger_parameters ls hl hs
  change 1 ≤ c at hc
  change g ≤ ls.length at hg
  change u≠v at huv
  have hgs : c+2 ≤ P.length := by simpa [ls,labels,g] using hg
  have hword : slice ls 1 g=List.replicate c u++[v] := run_word ls u c rfl hg
  have htP : 1∈trigOcc ls A u c v := by
    simp only [trigOcc,List.mem_filter,List.mem_range,decide_eq_true_eq]
    exact ⟨by dsimp [g] at hg; omega,by simpa [show 1+c+1=g by dsimp [g]; omega] using hword,h1⟩
  have hstart := first_trigger_image ls A u v c htP h0
  have hactive := (trigger_boundary ls A u v (.marker i) c 1 huv htP).2
  rw [show 1+c+1=c+2 by omega,hstart] at hactive
  have bits : D.getD g false=true := hactive
  have hz : g ≤ Z.length := by
    have hEnd := (payload_spec P A i w u c v huv).2.1
    have hh := (rho_strict ls A u c v).monotone hg
    change padRho ls A u c v g  ≤  padRho ls A u c v ls.length at hh
    rw [hstart] at hh
    simpa [Z,payload,paddedNodes,expand,ls,labels] using hh.trans_eq
      (by simpa [paddedNodes,expand,ls,labels] using hEnd.symm :
        padRho ls A u c v ls.length=(payload P A i w u c v).length)
  have hQ : 1 ≤ Z.length/g := (Nat.le_div_iff_mul_le (show 0<g by dsimp [g]; omega)).mpr (by simpa using hz)
  have hzero : p.2.2.2.2.2.1.getD 0 false=false := by
    change (groupedBits D (Z.length/g) g).getD 0 false=false
    simp [groupedBits,D,paddedBits,pad,List.getD]
  have hone : p.2.2.2.2.2.1.getD 1 false=true := by
    change (groupedBits D (Z.length/g) g).getD 1 false=true
    simpa [groupedBits,List.getD_eq_getElem?_getD,show 1<Z.length/g+1 by omega] using bits
  exact ⟨huv,hgs,hstart,hzero,hone⟩

end ExactPatternStream.Proof85SoundProof

namespace ExactPatternStream.Proof85CompletenessProof
open ExactPatternStream Proof85ResidualProof

theorem top_cons (a : Level) (B : List Level) (h : B ≠ []) :
    lvl (a::B) (topIndex (a::B))=lvl B (topIndex B) := by
  cases B with
  | nil => contradiction
  | cons b bs => simp [lvl,topIndex,List.getD]

private def Stops (B : List Level) : Prop :=
  (lvl B (topIndex B)).c=(lvl B (topIndex B)).mi

private theorem stops_aux (F : GroupHash) (fuel i w : ℕ) (P : List ParseTree)
    (AP : List Bool) (T : List ParseTree) (AT : List Bool) (RP RT sP sT : List ParseTree)
    (hf : P.length ≤ fuel) : Stops (buildFrom F fuel i w P AP T AT RP RT sP sT) := by
  induction fuel generalizing i w P AP T AT RP RT sP sT with
  | zero =>
    have hP : P=[] := List.length_eq_zero_iff.mp (by omega)
    subst P; rfl
  | succ f ih =>
    rw [buildFrom]
    dsimp only
    split_ifs with h₁ h₂
    · simpa [Stops,topIndex,lvl,lastLevel,Level.mi,labels,List.getD] using
        (show 0=P.length-1 by simp only [labels,List.length_map] at h₁; omega)
    · simpa [Stops,topIndex,lvl,lastLevel,Level.mi,List.getD,labels] using h₂
    · unfold Stops
      rw [top_cons _ _ (by apply buildFrom_ne_nil)]
      apply ih
      obtain ⟨hc,hspan,huv⟩ := trigger_parameters (labels P) h₁ h₂
      have h := parent_length F i w _ (runLength (labels P) ((labels P).getD 1 default)) _ P AP huv
      simp only [labels,List.length_map] at hspan
      by_contra! hh
      have ht := Nat.mul_le_mul (by omega : 3≤runLength (labels P) ((labels P).getD 1 default)+2) hh
      omega

theorem terminal_run (F : GroupHash) (P T : List ℕ) :
    let B := build F P T
    (lvl B (topIndex B)).c=(lvl B (topIndex B)).mi := by
  apply stops_aux
  simp

/-- These are the three occurrence invariants in the proof of Lemma 5.2. -/
def Tracks (m a : ℕ) (L : Level) (x : ℕ) : Prop :=
  x∈occSet L ∧ L.e x≤L.Tbar.length ∧
    slice L.Tbar ((x+L.mi)*L.w) (L.e x)=L.Res ∧ L.γ (L.e x)=a+m

private theorem map_slice {A C : Type} (f : A → C) (x : List A) (a b : ℕ) :
    slice (x.map f) a b=(slice x a b).map f := by simp [slice]

theorem accept_tracked {β : Type*} [DecidableEq β] (F : GroupHash) (fR : List Leaf → β)
    (P T : List ℕ) (a x : ℕ) (h : let B:=build F P T; Tracks P.length a (lvl B (topIndex B)) x) :
    (a:ℤ)∈matchSet F fR P T := by
  let B := build F P T
  let L := lvl B (topIndex B)
  have hc : L.c=L.mi := terminal_run F P T
  obtain ⟨⟨hx,ha,he⟩,_,hres,hγ⟩ := h
  apply Finset.mem_image.mpr
  refine ⟨x,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),ha,?_,?_⟩,?_⟩
  · change slice (labels L.T) x (x+L.c)=slice (labels L.P) 1 (L.c+1)
    rw [hc]; simpa only [labels,map_slice] using congrArg (List.map ParseTree.label) he
  · apply congrArg fR
    change slice L.Tbar ((x+L.c)*L.w) ((x+L.c)*L.w+L.Res.length)=L.Res
    rw [hc]; exact hres
  · change (L.γ ((x+L.c)*L.w+L.Res.length):ℤ)-P.length=a
    rw [hc]
    change (L.γ (L.e x):ℤ)-P.length=a
    rw [hγ]; omega

end ExactPatternStream.Proof85CompletenessProof

namespace ExactPatternStream.Proof85CompletenessProof
open ExactPatternStream
open Proof85ResidualProof

private def First (P T : List ℕ) (L : Level) : Prop :=
  L.P=(.base Leaf.guard false :: P.map (fun a => ParseTree.base (.sym a) true)) ∧
  L.T=T.map (fun a => ParseTree.base (.sym a) true) ∧
  L.AT=List.replicate (T.length+1) true ∧ L.stackP=[] ∧ L.stackT=[] ∧ L.w=1

private theorem first_level (F : GroupHash) (P T : List ℕ) : First P T (lvl (build F P T) 0) := by
  unfold build
  rw [buildFrom]
  dsimp only
  split_ifs <;> exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem initial_track (F : GroupHash) (P T : List ℕ) {a : ℕ} (h : a∈occ P T) :
    Tracks P.length a (lvl (build F P T) 0) a := by
  let L := lvl (build F P T) 0
  obtain ⟨hp,ht,hA,hRP,hRT,hw⟩ := first_level F P T
  change L.P=_ at hp
  change L.T=_ at ht
  change L.AT=_ at hA
  change L.stackP=[] at hRP
  change L.stackT=[] at hRT
  change L.w=1 at hw
  have he := (Finset.mem_filter.mp h).2
  change slice T a (a+P.length)=P at he
  have hlen := congrArg List.length he
  simp [slice] at hlen
  have ha := (Finset.mem_range.mp (Finset.mem_filter.mp h).1)
  have hEnd : a+P.length ≤ T.length := by omega
  have hm : L.mi=P.length := by simp [Level.mi,hp]
  have hr : L.Res=[] := by simp [Level.Res,hRP,leavesOf]
  have htbar : L.Tbar=T.map Leaf.sym := by
    have aux (Z : List ℕ) : Z.flatMap (fun a => [Leaf.sym a])=Z.map Leaf.sym := by
      induction Z with | nil => rfl | cons x xs ih => simp [ih]
    simp [aux,Level.Tbar,ht,hRT,leavesOf,List.flatMap_map,Function.comp_def,ParseTree.leaves]
  have he' : L.e a=a+P.length := by simp [Level.e,hm,hw,hr]
  have htlen : L.Tbar.length=T.length := by simp [htbar]
  change Tracks P.length a L a
  refine ⟨⟨?_,?_,?_⟩,?_,?_,?_⟩
  · simp [ht]; omega
  · simp [hA,List.getD_eq_getElem?_getD,show a<T.length+1 by omega]
  · have hh : (P.map (fun a => ParseTree.base (.sym a) true)).take P.length=P.map (fun a => ParseTree.base (.sym a) true) := List.take_of_length_le (by simp)
    simpa [hm,ht,hp,slice,hh] using congrArg (List.map (fun a => ParseTree.base (.sym a) true)) he
  · omega
  · simp [he',hm,hw,hr,slice]
  · have htake : min (a+P.length) T.length=a+P.length := Nat.min_eq_left hEnd
    have hf : erase ((T.map Leaf.sym).take (a+P.length)) .hash=(T.map Leaf.sym).take (a+P.length) := by
      apply List.filter_eq_self.mpr
      intro y hy
      obtain ⟨z,_,rfl⟩ := List.mem_map.mp (List.mem_of_mem_take hy)
      simp
    simpa [Level.γ,he',htbar,slice,hf,htake]

/-- The only hypothesis is the one-level transport of a tracked genuine occurrence.
Its conclusion is exactly public Lemma 5.2, for all choices of either hash. -/
theorem complete_of_transport (F : GroupHash) (P T : List ℕ)
    (step : let B:=build F P T; ∀ a∈occ P T, ∀ i<topIndex B, ∀ x,
      Tracks P.length a (lvl B i) x → Tracks P.length a (lvl B (i+1)) ((lvl B i).jump x))
    {β : Type*} [DecidableEq β] (fR : List Leaf → β) :
    ∀ a∈occ P T, (a:ℤ)∈matchSet F fR P T := by
  let B := build F P T
  intro a ha
  have path (j : ℕ) (hj : j ≤ topIndex B) : ∃ x, Tracks P.length a (lvl B j) x := by
    induction j with
    | zero => exact ⟨a,initial_track F P T ha⟩
    | succ j ih =>
      obtain ⟨x,hx⟩ := ih (by omega)
      exact ⟨_,step a ha j (show j<topIndex B by omega) x hx⟩
  obtain ⟨x,hx⟩ := path _ le_rfl
  exact accept_tracked F fR P T a x hx

end ExactPatternStream.Proof85CompletenessProof

namespace ExactPatternStream.Proof85CompletenessProof
open ExactPatternStream

theorem root_shapes (P T : List ℕ) :
    Shape 1 (.base Leaf.guard false::P.map (fun a => ParseTree.base (.sym a) true))
      (false::List.replicate (P.length+1) true) [] ∧
    Shape 1 (T.map (fun a => ParseTree.base (.sym a) true)) (List.replicate (T.length+1) true) [] := by
  constructor
  · constructor
    · simp
    · intro j hj
      cases j with
      | zero => rfl
      | succ j =>
        simp only [List.length_cons,List.length_map,Nat.add_lt_add_iff_right] at hj
        simp [nodeAnn,List.getD,List.getElem?_eq_getElem,show j<P.length+1 by omega]
    · intro i; simp [labels,ParseTree.label,List.map_map,Function.comp_def]
    · intro t ht
      rcases List.mem_cons.mp ht with rfl|hm
      · rfl
      · obtain ⟨a,_,rfl⟩ := List.mem_map.mp hm; rfl
    · decide
  · constructor
    · simp
    · intro j hj
      simp only [List.length_map] at hj
      simp [nodeAnn,List.getD,show j<T.length+1 by omega]
    · intro i; simp [labels,ParseTree.label,List.map_map,Function.comp_def]
    · intro t ht; obtain ⟨a,_,rfl⟩ := List.mem_map.mp ht; rfl
    · decide

end ExactPatternStream.Proof85CompletenessProof

namespace ExactPatternStream.Proof85CompletenessProof
open ExactPatternStream Proof85ResidualProof

def BothShapes (L : Level) := Shape L.w L.P L.AP L.stackP ∧ Shape L.w L.T L.AT L.stackT

private theorem all_shapes (F : GroupHash) (fuel i w : ℕ) (P T : List ParseTree) (A C : List Bool)
    (RP RT sP sT : List ParseTree) (hp : Shape w P A sP) (ht : Shape w T C sT) :
    ∀ L ∈ buildFrom F fuel i w P A T C RP RT sP sT, BothShapes L := by
  induction fuel generalizing i w P T A C RP RT sP sT with
  | zero =>
    intro L hL; simp only [buildFrom,List.mem_singleton] at hL; subst L; exact ⟨hp,ht⟩
  | succ fuel ih =>
    rw [buildFrom]
    dsimp only
    split_ifs with hl hs
    · intro L hL; rcases List.mem_singleton.mp hL with rfl; exact ⟨hp,ht⟩
    · intro L hL; rcases List.mem_singleton.mp hL with rfl; exact ⟨hp,ht⟩
    · intro L hL
      rcases List.mem_cons.mp hL with rfl|hm
      · exact ⟨hp,ht⟩
      · have huv := (trigger_parameters (labels P) hl hs).2.2
        exact ih _ _ _ _ _ _ _ _ _ _ (groups_shape F i w _ _ _ P A sP huv hp)
          (groups_shape F i w _ _ _ T C sT huv ht) L hm

theorem reachable_shape (F : GroupHash) (P T : List ℕ) (j : ℕ) (hj : j≤topIndex (build F P T)) :
    BothShapes (lvl (build F P T) j) := by
  let B:=build F P T
  have hn : B≠[] := by apply buildFrom_ne_nil
  have hj' : j<B.length := by change j≤B.length-1 at hj; have := List.length_pos_iff.mpr hn; omega
  have hmem : lvl B j ∈ B := by simpa [lvl,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hj'] using List.getElem_mem hj'
  obtain ⟨hp,ht⟩ := root_shapes P T
  exact all_shapes F _ _ _ _ _ _ _ _ _ _ _ hp ht _ hmem

end ExactPatternStream.Proof85CompletenessProof

namespace ExactPatternStream.Proof85SoundProof
open ExactPatternStream Proof85CompletenessProof

theorem terminal_candidate {β : Type*} [DecidableEq β] (F : GroupHash) (f : List Leaf → β)
    (P T : List ℕ) (a : ℤ)
    (hres : let B:=build F P T; let L:=lvl B (topIndex B)
      ∀ k≤L.T.length, L.AT.getD k false=true →
      slice (labels L.T) k (k+L.c)=slice (labels L.P) 1 (L.c+1) →
      f (L.scan k)=f L.Res → L.scan k=L.Res)
    (ha : a∈matchSet F f P T) :
    let B:=build F P T; let L:=lvl B (topIndex B)
    ∃ k∈L.Mi, (L.γ (L.e k):ℤ)-P.length=a := by
  let B:=build F P T
  let L:=lvl B (topIndex B)
  have hc : L.c=L.mi := terminal_run F P T
  obtain ⟨k,hk,he⟩ := Finset.mem_image.mp ha
  obtain ⟨hr,act,eqs,hash⟩ := Finset.mem_filter.mp hk
  have hk' : k≤L.T.length := by have := Finset.mem_range.mp hr; exact Nat.lt_succ_iff.mp this
  have hs : L.scan k=L.Res := hres k hk' act eqs hash
  change slice (labels L.T) k (k+L.c)=slice (labels L.P) 1 (L.c+1) at eqs
  rw [hc] at eqs
  have hlen := congrArg List.length eqs
  simp [slice,labels,Level.mi] at hlen
  have hfit : k+L.mi≤L.T.length := by unfold Level.mi; omega
  have hw := (reachable_shape F P T _ le_rfl).2.width
  have htlen := flat_length ParseTree.leaves L.T L.w hw
  have hstart : (k+L.mi)*L.w≤L.Tbar.length := by
    have h := Nat.mul_le_mul_right L.w hfit
    simpa [Level.Tbar,leavesOf,List.flatMap_append,htlen] using
      h.trans (Nat.le_add_right _ (leavesOf L.stackT).length)
  change slice L.Tbar ((k+L.c)*L.w) ((k+L.c)*L.w+L.Res.length)=L.Res at hs
  rw [hc] at hs
  have hh := congrArg List.length hs
  simp [slice] at hh
  refine ⟨k,⟨⟨hk',act⟩,eqs,?_,hs⟩,?_⟩
  · change (k+L.mi)*L.w+L.Res.length≤L.Tbar.length; omega
  · change (L.γ ((k+L.c)*L.w+L.Res.length):ℤ)-P.length=a at he
    rw [hc] at he; exact he

theorem initial_candidate (F : GroupHash) (P T : List ℕ) (x : ℕ)
    (hx : x∈(lvl (build F P T) 0).Mi) :
    x∈occ P T ∧ (lvl (build F P T) 0).γ ((lvl (build F P T) 0).e x) = x+P.length := by
  let L:=lvl (build F P T) 0
  have h : L.P=(.base Leaf.guard false :: P.map (fun a => ParseTree.base (.sym a) true)) ∧
      L.T=T.map (fun a => ParseTree.base (.sym a) true) ∧ L.stackP=[] ∧ L.stackT=[] ∧ L.w=1 := by
    unfold L build; rw [buildFrom]; dsimp only; split_ifs <;> exact ⟨rfl,rfl,rfl,rfl,rfl⟩
  obtain ⟨hp,ht,hp',ht',hw⟩ := h
  have hm : L.mi=P.length := by simp [Level.mi,hp]
  obtain ⟨⟨hbound,_⟩,hs,_,_⟩ := hx
  change slice (labels L.T) x (x+L.mi)=slice (labels L.P) 1 (L.mi+1) at hs
  have hraw : (slice T x (x+P.length)).map Label.raw=P.map Label.raw := by
    have hh : (P.map Label.raw).take P.length=P.map Label.raw := List.take_of_length_le (by simp)
    simpa [slice,labels,hm,hp,ht,ParseTree.label,List.map_map,Function.comp_def,hh] using hs
  have he : slice T x (x+P.length)=P := by
    let unraw : Label → ℕ := fun l => match l with | .raw a => a | _ => 0
    simpa [unraw,List.map_map,Function.comp_def] using congrArg (List.map unraw) hraw
  have hlen := congrArg List.length he
  simp [slice] at hlen
  change x≤L.T.length at hbound
  rw [ht,List.length_map] at hbound
  have hfit : x+P.length≤T.length := by omega
  have hok : x∈occ P T := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),he⟩
  exact ⟨hok,(initial_track F P T hok).2.2.2⟩

/-- Descend any accepted candidate to the input, preserving its integer start. -/
theorem descend (F : GroupHash) (P T : List ℕ) (a : ℤ)
    (step : let B:=build F P T; ∀ j<topIndex B, ∀ y∈(lvl B (j+1)).Mi,
      ∃ x∈(lvl B j).Mi,(lvl B j).γ ((lvl B j).e x)=(lvl B (j+1)).γ ((lvl B (j+1)).e y))
    (top : let B:=build F P T; let L:=lvl B (topIndex B)
      ∃ k∈L.Mi, (L.γ (L.e k):ℤ)-P.length=a) :
    ∃ x∈occ P T, (x:ℤ)=a := by
  let B:=build F P T
  have down (j : ℕ) (hj : j≤topIndex B) (y : ℕ) (hy : y∈(lvl B j).Mi)
      (he : ((lvl B j).γ ((lvl B j).e y):ℤ)-P.length=a) :
      ∃ x∈occ P T, (x:ℤ)=a := by
    induction j generalizing y with
    | zero =>
      obtain ⟨hok,hγ⟩ := initial_candidate F P T y hy
      change ((lvl (build F P T) 0).γ _ :ℤ)-P.length=a at he
      rw [hγ] at he
      exact ⟨y,hok,by push_cast at he; omega⟩
    | succ j ih =>
      obtain ⟨x,hx,hγ⟩ := step j (show j<topIndex B by omega) y hy
      exact ih (by omega) x hx (by rw [hγ]; exact he)
  obtain ⟨k,hk,he⟩ := top
  exact down _ le_rfl k hk he

end ExactPatternStream.Proof85SoundProof

namespace ExactPatternStream.Proof85CompletenessProof
open ExactPatternStream

/-- A whole block of new residual nodes precedes the old residual prefix, even if the
endpoint is in the lower-level text suffix. -/
theorem prepend_residual (S : List ParseTree) (tail : List Leaf) (w a b d : ℕ)
    (hab : a ≤ b) (hb : b ≤ S.length) (hw : ∀ t∈S,t.leaves.length=w) :
    let Y:=leavesOf S++tail
    slice Y (a*w) (b*w+d)=leavesOf (slice S a b) ++ (Y.drop (b*w)).take d := by
  let Y:=leavesOf S++tail
  have habw := Nat.mul_le_mul_right w hab
  have hbw : b*w ≤ (leavesOf S).length := (Nat.mul_le_mul_right w hb).trans_eq
    (flat_length _ _ w hw).symm
  have ha := (flat_take_drop ParseTree.leaves S w a hw).2
  have cut : slice Y (a*w) (b*w)=leavesOf (slice S a b) := by
    unfold slice
    have hp : (b-a)*w  ≤  ((S.drop a).flatMap ParseTree.leaves).length := by
      rw [flat_length _ _ w (fun t ht => hw t (List.mem_of_mem_drop ht)),List.length_drop]
      exact Nat.mul_le_mul_right w (Nat.sub_le_sub_right hb _)
    rw [← Nat.sub_mul]
    change (((leavesOf S++tail).drop (a*w)).take ((b-a)*w))=_
    rw [List.drop_append,Nat.sub_eq_zero_of_le (habw.trans hbw),List.drop_zero]
    change (((S.flatMap ParseTree.leaves).drop (a*w)++tail).take ((b-a)*w))=_
    rw [ha,List.take_append_of_le_length hp]
    exact (flat_take_drop _ _ w (b-a) (fun t ht => hw t (List.mem_of_mem_drop ht))).1
  change slice Y (a*w) (b*w+d)=_
  rw [← cut]
  unfold slice
  rw [show b*w+d-a*w=(b*w-a*w)+d by omega,List.take_add,List.drop_drop,
    show a*w+(b*w-a*w)=b*w by omega]

theorem residual_step (S : List ParseTree) (r : ℕ→ℕ) (hr : StrictMono r) (h0 : r 0=0)
    (tail old : List Leaf) (new : List ParseTree) (i w q a : ℕ) (hq : q ≤ S.length)
    (hd : old.length ≤ w) (hw : ∀ t∈S,t.leaves.length=w)
    (ho : ((leavesOf S++tail).drop (q*w)).take old.length=old)
    (ha : a+new.length=r q)
    (hcopy : slice (expand S r (.padding i w)) a (r q)=new) :
    let H:=expand S r (.padding i w)
    let Y:=leavesOf H++tail
    let endp:=a*w+(leavesOf new++old).length
    endp ≤ Y.length ∧ slice Y (a*w) endp=leavesOf new++old ∧
      erase (Y.take endp) .hash = erase ((leavesOf S++tail).take (q*w+old.length)) .hash := by
  let H:=expand S r (.padding i w)
  have hH := expanded_width S r i w hw
  have hl : (leavesOf new).length=new.length*w := by
    apply flat_length
    intro t ht
    rw [← hcopy] at ht
    exact hH _ (List.mem_of_mem_drop (List.mem_of_mem_take ht))
  have he : a*w+(leavesOf new++old).length=r q*w+old.length := by
    rw [List.length_append,hl,← ha,Nat.add_mul]; omega
  obtain ⟨hnext,hraw⟩ := endpoint_transport S r hr h0 tail i w q old.length hq hd hw
  have hb : r q ≤ H.length := by simpa [H,expand] using hr.monotone hq
  have hpart := prepend_residual H tail w a (r q) old.length (by omega) hb hH
  change slice (leavesOf H++tail) _ _ = leavesOf (slice H _ _) ++ _ at hpart
  rw [hcopy,hnext,ho] at hpart
  have hlen := congrArg List.length hpart
  have hs : r q*w  ≤  (leavesOf H++tail).length := by
    simp only [List.length_append]
    have := (Nat.mul_le_mul_right w hb).trans_eq (flat_length _ _ w hH).symm
    change _  ≤  (leavesOf H).length at this
    omega
  simp only [slice,List.length_take,List.length_drop,List.length_append,hl] at hlen
  dsimp only
  rw [he]
  refine ⟨?_,hpart,hraw⟩
  change r q*w+old.length  ≤  (leavesOf H++tail).length
  rw [← ha,Nat.add_mul] at *
  simp only [List.length_append] at *
  omega

end ExactPatternStream.Proof85CompletenessProof

namespace ExactPatternStream.Proof85WeightProof
open ExactPatternStream
open Proof85ResidualProof

def cost (B : List Level) (j : ℕ) := ∑ i ∈ Finset.range j, Nat.clog 2 ((lvl B i).c+2)

theorem cost_zero (B : List Level) : cost B 0=0 := by simp [cost]

theorem cost_tail (L : Level) (B : List Level) (j : ℕ) :
    cost (L::B) (j+1)=Nat.clog 2 (L.c+2)+cost B j := by
  rw [cost,Finset.sum_range_succ']
  simp [cost,lvl,List.getD,Nat.add_comm]

private theorem ceil_power (g : ℕ) (hg : 2≤g) : 2^Nat.clog 2 g ≤ g^2 := by
  have hp := Nat.clog_pos (by decide : 1<2) (show 1<g by omega)
  have h := Nat.pow_pred_clog_lt_self (by decide : 1<2) (show 1<g by omega)
  have he : (Nat.clog 2 g).pred+1=Nat.clog 2 g := Nat.succ_pred_eq_of_pos hp
  calc
    _ = 2^(Nat.clog 2 g).pred*2 := by rw [← pow_succ,he]
    _ ≤ g*2 := Nat.mul_le_mul_right _ h.le
    _ ≤ g^2 := by nlinarith

theorem cost_bound {σ : ℕ} (P T : List (Fin σ)) (ω : Seeds σ P.length)
    (hm : 1≤P.length) {j : ℕ} (hj : j≤topIndex (seededBuild P T ω)) :
    cost (seededBuild P T ω) j ≤ bigL σ P.length := by
  let F := seededF ω
  let B := seededBuild P T ω
  let g (i : ℕ) := (lvl B i).c+2
  have hg : (∏ i ∈ Finset.range (topIndex B), g i) ≤ (P.length+1)^3 := by
    simpa [g,B,seededBuild,F,rawStr] using (group_sizes_product F (rawStr P) (rawStr T))
  have hprefix : (∏ i ∈ Finset.range j, g i) ≤ ∏ i ∈ Finset.range (topIndex B), g i :=
    Finset.prod_le_prod_of_subset_of_one_le' (Finset.range_mono hj) (fun i _ _ => by dsimp [g]; omega)
  have hσ : 1≤σ := lt_of_le_of_lt (Nat.zero_le _) (P[0]'hm).isLt
  let q := Nat.clog 2 (P.length+σ)
  have hm2 : P.length+1≤2^q := (Nat.add_le_add_left hσ _).trans (Nat.le_pow_clog (by decide) _)
  apply (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp
  calc
    2 ^ cost B j = ∏ i ∈ Finset.range j, (2:ℕ)^Nat.clog 2 (g i) :=
      (Finset.prod_pow_eq_pow_sum _ _ _).symm
    _ ≤ ∏ i ∈ Finset.range j, g i ^ 2 :=
      Finset.prod_le_prod' (fun i _ => ceil_power _ (by dsimp [g]; omega))
    _ = (∏ i ∈ Finset.range j, g i)^2 := Finset.prod_pow _ _ _
    _ ≤ ((P.length+1)^3)^2 := Nat.pow_le_pow_left (hprefix.trans hg) _
    _ ≤ ((2^q)^3)^2 := Nat.pow_le_pow_left (Nat.pow_le_pow_left hm2 _) _
    _ = 2^(q*6) := by rw [← pow_mul,← pow_mul]
    _ ≤ 2^bigL σ P.length := Nat.pow_le_pow_right (by decide) (by dsimp [q,bigL]; omega)

theorem exp_bound {σ m d : ℕ} (hd : d≤bigL σ m) :
    Real.exp ((d:ℝ)*(2:ℝ)⁻¹^kCnt σ m) ≤ 2 := by
  have h : 4*bigL σ m ≤ 2^kCnt σ m := Nat.le_pow_clog (by decide) _
  have hh : (4:ℝ)*(d:ℝ) ≤ (2:ℝ)^kCnt σ m := by exact_mod_cast ((Nat.mul_le_mul_left 4 hd).trans h)
  have hp : (0:ℝ)<(2:ℝ)^kCnt σ m := by positivity
  have he : (d:ℝ)*(2:ℝ)⁻¹^kCnt σ m ≤ 1/4 := by
    rw [inv_pow, ← div_eq_mul_inv]
    apply (div_le_iff₀ hp).mpr
    linarith
  exact (Real.exp_le_exp.mpr (he.trans (by linarith [Real.log_two_gt_d9]))).trans_eq
    (Real.exp_log (by norm_num : (0:ℝ)<2))

end ExactPatternStream.Proof85WeightProof

namespace ExactPatternStream.Proof85SoundProof
open ExactPatternStream Proof85CompletenessProof

def remaining (L : Level) := wt (leavesOf (L.P.drop 1) ++ L.Res)

private theorem add_weight (X Y : List Leaf) : wt (X++Y)=wt X+wt Y := by simp [wt]

private theorem weight_lists (P T : List ParseTree) (hs : labels P=labels T)
    (hw : ∀ p∈P, ∀ t∈T, p.label=t.label → wt p.leaves ≤ 2*wt t.leaves) :
    wt (leavesOf P) ≤ 2*wt (leavesOf T) := by
  induction P generalizing T with
  | nil => simp [leavesOf,wt]
  | cons p ps ih =>
    cases T with
    | nil => simp [labels] at hs
    | cons t ts =>
      obtain ⟨he,hs'⟩ := List.cons.inj hs
      have ha:=hw p (by simp) t (by simp) he
      have hb:=ih ts hs' (fun p hp t ht => hw p (by simp [hp]) t (by simp [ht]))
      change wt (p.leaves++leavesOf ps)≤2*wt (t.leaves++leavesOf ts)
      rw [add_weight,add_weight]; omega

theorem candidate_weight {σ : ℕ} (P T : List (Fin σ)) (ω : Seeds σ P.length)
    (hm : 1≤P.length) (hmn : P.length≤T.length) (hn : T.length≤2*P.length)
    (j x : ℕ) (hj : j≤topIndex (seededBuild P T ω)) (hx : x∈(lvl (seededBuild P T ω) j).Mi) :
    let L:=lvl (seededBuild P T ω) j
    remaining L ≤ 2*wt (slice L.Tbar (x*L.w) (L.e x)) := by
  let B:=seededBuild P T ω
  let L:=lvl B j
  obtain ⟨⟨hxl,_⟩,he,_,hr⟩:=hx
  change slice (labels L.T) x (x+L.mi)=slice (labels L.P) 1 (L.mi+1) at he
  change x≤L.T.length at hxl
  have hlen:=congrArg List.length he
  simp [slice,labels,Level.mi] at hlen
  have hend : x+L.mi≤L.T.length := by unfold Level.mi; omega
  let U:=slice L.T x (x+L.mi)
  have htake : (L.P.drop 1).take L.mi=L.P.drop 1 := List.take_of_length_le (by simp [Level.mi])
  have hmap : labels (L.P.drop 1)=labels U := by
    have hP : slice L.P 1 (L.mi+1)=L.P.drop 1 := by simpa only [slice,Nat.add_sub_cancel] using htake
    have maps (S : List ParseTree) (i j : ℕ) : slice (labels S) i j=labels (slice S i j) := by simp [slice,labels]
    simpa only [maps,hP,U] using he.symm
  have hw := ExactPatternStream.lemma_7_6 P T hm hmn hn ω j hj
  have hh := weight_lists (L.P.drop 1) U hmap (by
    intro p hp t ht heq
    have ht' : t∈L.T := List.mem_of_mem_drop (List.mem_of_mem_take ht)
    have hreal := (hw p (List.mem_of_mem_drop hp) t ht' heq).1
    exact_mod_cast (show (wt p.leaves:ℝ)≤2*(wt t.leaves:ℝ) by linarith))
  have hshape := (reachable_shape (seededF ω) (rawStr P) (rawStr T) j hj).2
  have hpart := prepend_residual L.T (leavesOf L.stackT) L.w x (x+L.mi) L.Res.length (by omega) hend hshape.width
  have htotal : L.Tbar=leavesOf L.T++leavesOf L.stackT := leaves_append ..
  change slice L.Tbar ((x+L.mi)*L.w) ((x+L.mi)*L.w+L.Res.length)=L.Res at hr
  rw [htotal] at hr
  simp only [slice,Nat.add_sub_cancel_left] at hr
  change slice (leavesOf L.T++leavesOf L.stackT) (x*L.w) (L.e x)=leavesOf U++_ at hpart
  rw [hr,←htotal] at hpart
  change remaining L≤2*wt (slice L.Tbar (x*L.w) (L.e x))
  rw [hpart,remaining,add_weight,add_weight]
  omega

theorem depth_budget {σ : ℕ} (P T : List (Fin σ)) (ω : Seeds σ P.length) (hm : 1≤P.length)
    (j : ℕ) (hj : j≤topIndex (seededBuild P T ω)) : j≤bigL σ P.length := by
  apply le_trans _ (Proof85WeightProof.cost_bound P T ω hm hj)
  unfold Proof85WeightProof.cost
  calc
    j = ∑ _i ∈ Finset.range j, 1 := by simp
    _ ≤ _ := Finset.sum_le_sum (fun i _ => Nat.clog_pos (by decide) (by omega))

end ExactPatternStream.Proof85SoundProof

namespace ExactPatternStream.Proof85SoundProof
open ExactPatternStream Proof85CompletenessProof Proof85ResidualProof

def consumed (B : List Level) (j : ℕ) := ∑ i ∈ Finset.range j, wt (lvl B i).V'

private theorem consumed_cons (L : Level) (B : List Level) (j : ℕ) :
    consumed (L::B) (j+1)=wt L.V'+consumed B j := by
  rw [consumed,Finset.sum_range_succ']; simp [consumed,lvl,List.getD,Nat.add_comm]

private theorem base {P sP : List ParseTree} (L : Level) (B : List Level) (hp : L.P=P) (hr : L.stackP=sP) :
      remaining (lvl (L::B) 0)+consumed (L::B) 0=forestWeight (P.drop 1++sP) := by
    simp [lvl,List.getD,consumed,remaining,Level.Res,forestWeight,leaves_append,hp,hr]

private theorem local_balance (F : GroupHash) (fuel i w : ℕ) (P T : List ParseTree) (A C : List Bool)
    (RP RT sP sT : List ParseTree) (h0 : A.getD 0 false=false) (h1 : A.getD 1 false=true) :
    let B := buildFrom F fuel i w P A T C RP RT sP sT
    ∀ j<B.length, remaining (lvl B j)+consumed B j=forestWeight (P.drop 1++sP) := by
  dsimp only
  induction fuel generalizing i w P T A C RP RT sP sT with
  | zero =>
    intro j hj
    have : j=0 := by simpa [buildFrom] using hj
    subst j; apply base <;> rfl
  | succ fuel ih =>
    rw [buildFrom]; dsimp only
    split_ifs with hl hs
    · intro j hj; have : j=0 := by simpa using hj
      subst j; apply base <;> rfl
    · intro j hj; have : j=0 := by simpa using hj
      subst j; apply base <;> rfl
    · obtain ⟨huv,hg,hr,hz,ho⟩ := pattern_boundary F i w P A h0 h1 hl hs
      intro j hj
      cases j with
      | zero => apply base <;> rfl
      | succ j =>
        have hj' := Nat.lt_of_succ_lt_succ hj
        have hb := ih _ _ _ _ _ _ _ _ _ _ hz ho j hj'
        have hstep:=grouping_weight F i w _ _ _ P A sP huv hg hr
        rw [consumed_cons]
        change remaining _ + (forestWeight (slice P 1 _) + consumed _ j)=_
        rw [Nat.add_comm (forestWeight _) (consumed _ j), ←Nat.add_assoc]
        exact (congrArg (· + _) hb).trans hstep

theorem mass_balance (F : GroupHash) (P T : List ℕ) (j : ℕ) (hj : j≤topIndex (build F P T)) :
    remaining (lvl (build F P T) j)+consumed (build F P T) j=P.length := by
  let B:=build F P T
  have hn : B≠[] := by apply buildFrom_ne_nil
  have hj' : j<B.length := by change j≤B.length-1 at hj; have := List.length_pos_iff.mpr hn; omega
  have hm (S : List ℕ) : forestWeight (S.map fun a => ParseTree.base (.sym a) true)=S.length := by
    induction S with
    | nil => rfl
    | cons y ys ih =>
      change wt ([Leaf.sym y]++leavesOf _) = _
      rw [wt_add]; change 1+forestWeight (_ : List ParseTree)=_
      rw [ih]; simp [Nat.add_comm]
  have h:=local_balance F (P.length+2) 0 1 _ _ _ _ [] [] [] [] rfl (by simp [List.getD]) j hj'
  simpa [hm,build] using h

end ExactPatternStream.Proof85SoundProof

namespace ExactPatternStream.Proof85MainProof
theorem raw_occ {σ : ℕ} (P T : List (Fin σ)) : occ (rawStr P) (rawStr T) = occ P T := by
  ext a
  unfold occ
  rw [Finset.mem_filter, Finset.mem_filter]
  simp only [rawStr, List.length_map, slice, ← List.map_drop, ← List.map_take,
    List.map_inj_right (fun x y h => Fin.ext h)]


theorem uniform_complement {S : Type*} [Fintype S] [Nonempty S] (E : S → Prop) :
    unifProb E + unifProb (fun s => ¬E s) = 1 := by
  classical
  unfold unifProb
  rw [← add_div, ← Nat.cast_add, Finset.card_filter_add_card_filter_not,
    Finset.card_univ, div_self]
  exact_mod_cast (Fintype.card_pos : 0 < Fintype.card S).ne'


end ExactPatternStream.Proof85MainProof

namespace ExactPatternStream.Proof85SoundProof
open ExactPatternStream

def LocalEvent (B : List Level) (τ : ℝ) := ∀ r : ℕ, 1≤r → r≤topIndex B →
  (∀ x∈(lvl B r).Ai ∩ (lvl B r).Wi τ, Implication20 (lvl B (r-1)) (lvl B r) x) ∧
    ((∃ j<r, (lvl B j).IsHeavy τ) → ∀ x∈(lvl B r).Ai, Implication20 (lvl B (r-1)) (lvl B r) x)

def ReverseStep (B : List Level) := ∀ i<topIndex B, ∀ y∈(lvl B (i+1)).Mi,
  Implication20 (lvl B i) (lvl B (i+1)) y →
  (∃ x∈(lvl B i).UT, (lvl B i).jump x=y) ∧ ∀ x∈(lvl B i).UT, (lvl B i).jump x=y →
    x∈(lvl B i).Mi ∧ (lvl B i).γ ((lvl B i).e x)=(lvl B (i+1)).γ ((lvl B (i+1)).e y)

def ResidualEvent {σ p : ℕ} (P T : List (Fin σ)) (s : Seeds σ P.length × ZMod p) :=
  let B:=seededBuild P T s.1
  let L:=lvl B (topIndex B)
  ∀ k≤L.T.length, L.AT.getD k false=true →
    slice (labels L.T) k (k+L.c)=slice (labels L.P) 1 (L.c+1) →
    fR s.2 (L.scan k)=fR s.2 L.Res → L.scan k=L.Res

theorem all_candidates {σ : ℕ} (P T : List (Fin σ)) (ω : Seeds σ P.length)
    (hm : 1≤P.length) (hmn : P.length≤T.length) (hn : T.length≤2*P.length)
    (localGood : LocalEvent (seededBuild P T ω) ((P.length:ℝ)/(4*bigL σ P.length))) :
    let B:=seededBuild P T ω
    ∀ j<topIndex B, ∀ y∈(lvl B (j+1)).Mi, Implication20 (lvl B j) (lvl B (j+1)) y := by
  let B:=seededBuild P T ω
  let b:=bigL σ P.length
  let τ:=(P.length:ℝ)/(4*b)
  dsimp only
  intro j hj y hy
  let r:=j+1
  let L:=lvl B r
  have hd : r≤topIndex B := hj
  have hb := depth_budget P T ω hm r hd
  have hb' : (r:ℝ)≤b := by exact_mod_cast hb
  have hb1 : (1:ℝ)≤b := by have : 1≤b := le_trans (Nat.succ_le_succ (Nat.zero_le _)) hb; exact_mod_cast this
  have ht : 0≤τ := by positivity
  have hden : (4*(b:ℝ))*τ=P.length := by dsimp [τ]; field_simp
  obtain ⟨light,heavy⟩:=localGood r (by dsimp [r]; omega) hd
  by_cases existsHeavy : ∃ i<r, (lvl B i).IsHeavy τ
  · exact heavy existsHeavy y hy.1
  apply light y ⟨hy.1,hy.1.1,hy.2.2.1,?_⟩
  have cost : (consumed B r:ℝ)≤r*(2*τ) := by
    unfold consumed; push_cast
    calc
      _ ≤ ∑ _i ∈ Finset.range r, 2*τ := Finset.sum_le_sum (fun i hi => by
        have hi' := Finset.mem_range.mp hi
        exact le_of_lt (lt_of_not_ge (fun h => existsHeavy ⟨i,hi',h⟩)))
      _ = _ := by simp
  have hm' := mass_balance (seededF ω) (rawStr P) (rawStr T) r hd
  have balance : (remaining L:ℝ)+(consumed B r:ℝ)=P.length := by
    exact_mod_cast (show remaining L+consumed B r=P.length by simpa [L,B,seededBuild,rawStr] using hm')
  have hw := candidate_weight P T ω hm hmn hn r y hd hy
  have textw : (remaining L:ℝ) ≤ 2*(wt (slice L.Tbar (y*L.w) (L.e y)):ℝ) := by exact_mod_cast hw
  change τ ≤ (wt (slice L.Tbar (y*L.w) (L.e y)):ℝ)
  nlinarith [mul_le_mul_of_nonneg_right hb' ht,mul_le_mul_of_nonneg_right hb1 ht]

theorem sound_on_events {σ p : ℕ} (P T : List (Fin σ)) (s : Seeds σ P.length × ZMod p)
    (hm : 1≤P.length) (hmn : P.length≤T.length) (hn : T.length≤2*P.length)
    (down : ReverseStep (seededBuild P T s.1))
    (good : LocalEvent (seededBuild P T s.1) ((P.length:ℝ)/(4*bigL σ P.length)))
    (res : ResidualEvent P T s) : seededMatch P T s ⊆ occZ P T := by
  let B:=seededBuild P T s.1
  have hf:=all_candidates P T s.1 hm hmn hn good
  intro a ha
  have top:=terminal_candidate (seededF s.1) (fR s.2) (rawStr P) (rawStr T) a res ha
  obtain ⟨x,hx,eqn⟩:=descend (seededF s.1) (rawStr P) (rawStr T) a (by
    dsimp only
    intro j hj y hy
    obtain ⟨⟨x,hu,hj'⟩,hall⟩:=down j hj y hy (hf j hj y hy)
    exact ⟨x,hall x hu hj'⟩) top
  exact Finset.mem_image.mpr ⟨x,Proof85MainProof.raw_occ P T ▸ hx,eqn⟩

end ExactPatternStream.Proof85SoundProof

namespace ExactPatternStream.Proof85SoundProof
open ExactPatternStream

private theorem fourth_power {d : ℕ} (hd : 16≤d) : d^4≤2^d := by
  obtain ⟨a,rfl⟩:=Nat.exists_eq_add_of_le hd
  induction a with
  | zero => decide
  | succ a ih =>
    calc
      (16+(a+1))^4 ≤ 2*(16+a)^4 := by ring_nf; omega
      _ ≤ 2*2^(16+a) := Nat.mul_le_mul_left _ (ih (by omega))
      _ = _ := by rw [show 16+(a+1)=(16+a)+1 by omega,pow_succ,Nat.mul_comm]

theorem error_rate (K : ℝ) : ∃ C : ℕ, 1≤C ∧ ∀ (m σ : ℕ), C ≤ m →
    (2:ℝ)⁻¹^bigL σ m + K*(bigL σ m:ℝ)^4/(2:ℝ)^((hashB σ m:ℝ)/2)
      ≤ ((Real.logb 2 m)^2)⁻¹ := by
  obtain ⟨N,hN⟩:=exists_nat_gt (|K|+16)
  refine ⟨2^N,Nat.two_pow_pos N,?_⟩
  intro m σ hm
  let L:=bigL σ m
  let q:=Nat.clog 2 L
  let d:=Nat.clog 2 (m+σ)
  have hmd : m≤2^d := (Nat.le_add_right m σ).trans (Nat.le_pow_clog (by decide) _)
  have hNd : N≤d := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp (hm.trans hmd)
  have h16 : 16≤N := by
    have hn16 : (16:ℝ)≤N := by linarith [abs_nonneg K]
    exact_mod_cast hn16
  have hLb : 16≤L := by dsimp [L,bigL,d] at *; omega
  have hL : (0:ℝ)<L := by exact_mod_cast (by omega : 0<L)
  have hNj : (N:ℝ)≤L := by exact_mod_cast (show N≤L by dsimp [L,bigL,d] at *; omega)
  have hsize : 1+|K|≤(L:ℝ)^2 := by nlinarith [sq_nonneg ((L:ℝ)-1)]
  have hfour : (L:ℝ)^4≤(2:ℝ)^L := by exact_mod_cast fourth_power hLb
  have hlog0 : (0:ℝ)<Real.logb 2 m := by
    apply Real.logb_pos (by norm_num)
    exact_mod_cast ((show 1<2^N by exact Nat.one_lt_pow (by omega) (by decide)).trans_le hm)
  have hlog : Real.logb 2 m ≤ (L:ℝ) := by
    have hmpos : (0:ℝ) < m := by exact_mod_cast (lt_of_lt_of_le (by positivity : 0<2^N) hm)
    have hh:=Real.logb_le_logb_of_le (by norm_num : (1:ℝ)<2) hmpos (show (m:ℝ)≤(2:ℝ)^d by exact_mod_cast hmd)
    rw [Real.logb_pow,Real.logb_self_eq_one (by norm_num),mul_one] at hh
    exact hh.trans (by exact_mod_cast (show d≤L by dsimp [d,L,bigL]; omega))
  have hexp : (2:ℝ)^((hashB σ m:ℝ)/2)=(2:ℝ)^(q*8) := by
    rw [←Real.rpow_natCast]
    congr 1
    dsimp [hashB,q,L]; push_cast; ring
  have hp : (L:ℝ)^8 ≤ (2:ℝ)^(q*8) := by
    rw [pow_mul]
    exact pow_le_pow_left₀ hL.le (by exact_mod_cast Nat.le_pow_clog (by decide : 1<2) L) _
  change (2:ℝ)⁻¹^L+K*(L:ℝ)^4/_≤_
  rw [hexp,inv_pow,←one_div]
  calc
    _ ≤ 1/(L:ℝ)^4+|K| *(L:ℝ)^4/(L:ℝ)^8 := by
      apply add_le_add (one_div_le_one_div_of_le (by positivity) hfour)
      exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self K) (by positivity)) (by positivity)).trans
        (div_le_div_of_nonneg_left (by positivity) (by positivity) hp)
    _ = (1+|K|)/(L:ℝ)^4 := by field_simp <;> ring
    _ ≤ 1/(L:ℝ)^2 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_right hsize (sq_nonneg (L:ℝ))]
    _ ≤ _ := by rw [←one_div]; exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ hlog0.le hlog 2)

end ExactPatternStream.Proof85SoundProof

namespace ExactPatternStream.Proof85MainProof
def Soundness : Prop := ∀ k : ℕ, ∃ C : ℕ, ∀ (σ : ℕ) (P T : List (Fin σ)) (pR : ℕ) [Fact pR.Prime],
    C ≤ P.length → P.length ≤ T.length → T.length ≤ 2 * P.length → σ ≤ T.length ^ k →
    2 ^ (4 * bigL σ P.length) < pR →
    unifProb (fun s : Seeds σ P.length × ZMod pR => ¬ seededMatch P T s ⊆ occZ P T) ≤
      ((Real.logb 2 P.length) ^ 2)⁻¹


end ExactPatternStream.Proof85MainProof

namespace ExactPatternStream.Proof85SoundProof
open ExactPatternStream

def LocalBound : Prop := ∃ K : ℝ, ∀ (σ : ℕ) (P T : List (Fin σ)), 1≤P.length →
  P.length≤T.length → T.length≤2*P.length →
  1-K*(bigL σ P.length:ℝ)^4/(2:ℝ)^((hashB σ P.length:ℝ)/2) ≤
    unifProb (fun ω : Seeds σ P.length =>
      LocalEvent (seededBuild P T ω) ((P.length:ℝ)/(4*bigL σ P.length)))

def ReverseAll : Prop := ∀ (F : GroupHash) (P T : List ℕ), 1≤P.length → P.length≤T.length →
  T.length≤2*P.length → ReverseStep (build F P T)

private theorem unif_fst {S U : Type} [Fintype S] [Nonempty S] [Fintype U] [Nonempty U]
    (E : S → Prop) : unifProb (fun pair : S×U => E pair.1)=unifProb E := by
  classical
  have h : (Finset.univ.filter (fun pair : S×U => E pair.1)) =
      (Finset.univ.filter E) ×ˢ (Finset.univ : Finset U) := by ext x; simp
  unfold unifProb
  rw [h,Finset.card_product,Finset.card_univ,Fintype.card_prod,Nat.cast_mul,Nat.cast_mul]
  have hn : (Fintype.card U : ℝ)≠0 := by exact_mod_cast Fintype.card_ne_zero
  field_simp

private theorem unif_cover {S : Type} [Fintype S] (Bad A B : S→Prop)
    (h : ∀ x, Bad x → A x ∨ B x) : unifProb Bad≤unifProb A+unifProb B := by
  classical
  unfold unifProb
  rw [←add_div,←Nat.cast_add]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast ((Finset.card_le_card (show Finset.univ.filter Bad ⊆
    (Finset.univ.filter A) ∪ (Finset.univ.filter B) by intro x hx; simpa using h x (Finset.mem_filter.mp hx).2)).trans
    (Finset.card_union_le _ _))

theorem sound_of_local_and_reverse (localBound : LocalBound) (reverseAll : ReverseAll) : Proof85MainProof.Soundness := by
  obtain ⟨K,hK⟩:=localBound
  obtain ⟨C,hpos,hC⟩:=error_rate K
  intro k; refine ⟨C,?_⟩
  intro σ P T p hp hcut hmn hn _ hprime
  have hm:=hpos.trans hcut
  let A (ω : Seeds σ P.length) := LocalEvent (seededBuild P T ω) ((P.length:ℝ)/(4*bigL σ P.length))
  let R := ResidualEvent (p:=p) P T
  let Bad (s : Seeds σ P.length × ZMod p) := ¬seededMatch P T s⊆occZ P T
  have hA := hK σ P T hm hmn hn
  have hR := ExactPatternStream.lemma_7_7 p P T hm hmn hn hprime
  have h1 := Proof85MainProof.uniform_complement A
  have h2 := Proof85MainProof.uniform_complement R
  have hr (ω : Seeds σ P.length) : ReverseStep (seededBuild P T ω) :=
    reverseAll (seededF ω) _ _ (by simpa [rawStr] using hm) (by simpa [rawStr] using hmn) (by simpa [rawStr] using hn)
  have hcover := unif_cover Bad (fun s => ¬A s.1) (fun s => ¬R s) (by
    intro s hs; by_contra! h
    exact hs (sound_on_events P T s hm hmn hn (hr s.1) h.1 h.2))
  rw [unif_fst (fun x => ¬A x)] at hcover
  change 1-_≤unifProb A at hA
  change 1-_≤unifProb R at hR
  exact le_trans (show unifProb Bad≤_ by linarith only [hcover,hA,hR,h1,h2]) (hC P.length σ hcut)

end ExactPatternStream.Proof85SoundProof

open ExactPatternStream

/- All numbered lemmas used below have checked proofs. -/
theorem solution : ∀ k : ℕ, ∃ C : ℕ, ∀ (σ : ℕ) (P T : List (Fin σ)) (pR : ℕ) [Fact pR.Prime],
    C ≤ P.length → P.length ≤ T.length → T.length ≤ 2 * P.length → σ ≤ T.length ^ k →
    2 ^ (4 * bigL σ P.length) < pR →
    unifProb (fun s : Seeds σ P.length × ZMod pR => ¬ seededMatch P T s ⊆ occZ P T) ≤
      ((Real.logb 2 P.length) ^ 2)⁻¹ :=
  Proof85SoundProof.sound_of_local_and_reverse lemma_8_1 lemma_8_4
