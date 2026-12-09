-- Prove2me | solution 1 for DynApproxIdx.Main.lemma_7_5
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-09T14:20:57.005003+00:00
-- url     : https://prove2.me/submissions/141160eb-fc9e-41e1-b190-02023de26333

import Mathlib
import Definitions.hex_ea.hex_a6.Def_PMEdits_Main_Strings
import Definitions.hex_19.hex_70.Def_HammingSumset729_Approximation_Strings
import Definitions.hex_44.hex_f9.Def_DynApproxIdx_Main_Periodic

open DynApproxIdx.Main PMEdits.Main

/-- Positions inside odd, interior factors of a Q-decomposition. -/
private def Dirty (S : List (List ℕ)) (p : ℕ) : Prop :=
  ∃ j, 0 < j ∧ j+1 < S.length ∧ Odd j ∧ startPos S j ≤ p ∧ p < endPos S j

private def Spells (Q : List ℕ) (f : ℕ) (word : List ℕ) : Prop :=
  ∀ i < word.length, word[i]? = Q[(f+i) % Q.length]?

private theorem phase_add {a b d : ℕ} (h : a%d=b%d) (n : ℕ) :
    (a+n)%d=(b+n)%d := by rw [Nat.add_mod a n,Nat.add_mod b n,h]

private theorem join_spells {Q x y : List ℕ} {a b : ℕ} (hx : Spells Q a x) (hy : Spells Q b y)
    (h : (a+x.length)%Q.length = b%Q.length) : Spells Q a (x++y) := by
  intro i hi
  by_cases hix : i < x.length
  · rw [List.getElem?_append_left hix]; exact hx i hix
  · rw [List.getElem?_append_right (by omega),hy (i-x.length) (by simp only [List.length_append] at hi; omega)]
    have H := phase_add h (i-x.length)
    have he : a+x.length+(i-x.length)=a+i := by omega
    rw [he] at H
    exact congrArg (fun n => Q[n]?) H.symm

private theorem spells_word (Q : List ℕ) : Spells Q 0 Q := by
  intro i hi; simp [Nat.mod_eq_of_lt hi]

private theorem power_length (Q : List ℕ) (n : ℕ) : (qpow Q n).length=n*Q.length := by
  simp [qpow]

private theorem spells_power (Q : List ℕ) (n : ℕ) : Spells Q 0 (qpow Q n) := by
  induction n with
  | zero => intro i hi; simp [qpow] at hi
  | succ n ih =>
    have H : qpow Q (n+1)=Q++qpow Q n := by simp [qpow,List.replicate_succ]
    rw [H]; exact join_spells (spells_word Q) ih (by simp)

private theorem spells_final (Q : List ℕ) (ℓ n : ℕ) (hℓ : ℓ ≤ Q.length) :
    Spells Q 0 (qpow Q n ++ frag Q 0 ℓ) := by
  apply join_spells (spells_power Q n) (b:=0) _ (by simp [power_length])
  intro i hi
  simp [frag] at hi ⊢
  rw [List.getElem?_take_of_lt (by omega),Nat.mod_eq_of_lt (by omega)]

private theorem spells_initial (Q : List ℕ) (i n : ℕ) (hi : i ≤ Q.length) :
    Spells Q i (frag Q i Q.length ++ qpow Q n) ∧
      (i+(frag Q i Q.length ++ qpow Q n).length)%Q.length=0 := by
  have hf : frag Q i Q.length=Q.drop i := by simp [frag]
  have hl : i+(Q.drop i).length=Q.length := by simp; omega
  rw [hf]
  constructor
  · apply join_spells (b:=0) _ (spells_power Q n) (by rw [hl]; simp)
    intro j hj
    have H : i+j < Q.length := by simp at hj; omega
    simp [List.getElem?_drop,Nat.mod_eq_of_lt H]
  · rw [List.length_append,←Nat.add_assoc,hl,power_length,Nat.add_mod]; simp

/-- Clean factors have matched periodic phases at their boundaries. Dirty factors
reset the phase and mark all of their positions. -/
private inductive Pieces (Q : List ℕ) (D : ℕ → Prop) : ℕ → ℕ → List ℕ → Prop where
  | nil (a f : ℕ) : Pieces Q D a f []
  | clean {a f f' : ℕ} {w r : List ℕ} (hw : Spells Q f w)
      (hphase : (f+w.length)%Q.length=f'%Q.length)
      (tail : Pieces Q D (a+w.length) f' r) : Pieces Q D a f (w++r)
  | dirty {a f : ℕ} {w r : List ℕ} (hne : w≠[]) (mark : ∀ i < w.length, D (a+i))
      (tail : Pieces Q D (a+w.length) 0 r) : Pieces Q D a f (w++r)

private theorem piece_prefix {Q X : List ℕ} {a f : ℕ} {D : ℕ → Prop} (H : Pieces Q D a f X)
    (p : ℕ) (hp : p < X.length) (clean : ∀ i ≤ p, ¬D (a+i)) : X[p]? = Q[(f+p)%Q.length]? := by
  induction H generalizing p with
  | nil => simp at hp
  | @clean a f f' w r hw hf tail ih =>
    by_cases h : p < w.length
    · rw [List.getElem?_append_left h]; exact hw p h
    · have hlt : p-w.length < r.length := by simp only [List.length_append] at hp; omega
      rw [List.getElem?_append_right (by omega),ih (p-w.length) hlt (by
        intro j hj; simpa only [Nat.add_assoc] using clean (w.length+j) (by omega))]
      have K := phase_add hf (p-w.length)
      rw [show f+w.length+(p-w.length)=f+p by omega] at K
      exact congrArg (fun n => Q[n]?) K.symm
  | dirty h mark tail ih =>
    exact False.elim (clean 0 (by omega) (mark 0 (List.length_pos_iff.mpr h)))

private theorem piece_period {Q X : List ℕ} {a f : ℕ} {D : ℕ→Prop} (H : Pieces Q D a f X)
    (p : ℕ) (hp : p+Q.length < X.length) (clean : ∀ i, p ≤ i → i ≤ p+Q.length → ¬D (a+i)) :
    X[p+Q.length]?=X[p]? := by
  induction H generalizing p with
  | nil => simp at hp
  | @clean a f f' w r hw hf tail ih =>
    by_cases h : p < w.length
    · rw [List.getElem?_append_left h,hw p h]
      by_cases h' : p+Q.length < w.length
      · rw [List.getElem?_append_left h',hw _ h']
        simp [←Nat.add_assoc]
      · let j := p+Q.length-w.length
        have hj : j < r.length := by dsimp [j]; simp only [List.length_append] at hp; omega
        have hpre : ∀ i ≤ j, ¬D (a+w.length+i) := by
          intro i hi
          exact Nat.add_assoc a w.length i ▸ clean (w.length+i) (by omega) (by dsimp [j] at hi; omega)
        rw [List.getElem?_append_right (by omega),piece_prefix tail j hj hpre]
        have K := phase_add hf j
        have hj' : f+w.length+j=f+p+Q.length := by dsimp [j]; omega
        rw [hj',Nat.add_mod_right] at K
        exact congrArg (fun n => Q[n]?) K.symm
    · rw [List.getElem?_append_right (by omega),List.getElem?_append_right (by omega)]
      rw [show p+Q.length-w.length=p-w.length+Q.length by omega]
      apply ih
      · simp only [List.length_append] at hp; omega
      · intro i h1 h2
        simpa only [Nat.add_assoc] using clean (w.length+i) (by omega) (by omega)
  | @dirty a f w r hne mark tail ih =>
    by_cases h : p < w.length
    · exact False.elim (clean p le_rfl (by omega) (mark p h))
    · rw [List.getElem?_append_right (by omega),List.getElem?_append_right (by omega)]
      rw [show p+Q.length-w.length=p-w.length+Q.length by omega]
      apply ih
      · simp only [List.length_append] at hp; omega
      · intro i h1 h2
        simpa only [Nat.add_assoc] using clean (w.length+i) (by omega) (by omega)
private theorem start_next (Xs : List (List ℕ)) (j : ℕ) (hj : j < Xs.length) :
    startPos Xs (j+1)=startPos Xs j + Xs[j].length := by
  unfold startPos
  rw [List.take_succ_eq_append_getElem hj]; simp only [List.map_append,List.map_singleton,List.sum_append,List.sum_singleton]

private theorem start_mono (Xs : List (List ℕ)) {i j : ℕ} (h : i ≤ j) :
    startPos Xs i ≤ startPos Xs j := by
  induction j,h using Nat.le_induction with
  | base => exact le_rfl
  | succ k h ih =>
    by_cases H : k < Xs.length
    · rw [start_next Xs k H]; omega
    · simp [startPos,List.take_of_length_le (show Xs.length ≤ k by omega),
          List.take_of_length_le (show Xs.length ≤ k+1 by omega)] at ih ⊢
      exact ih

private theorem pieces_tail {Q X : List ℕ} {S : List (List ℕ)} (hS : IsQDecomp Q X S)
    (j : ℕ) (hj : 0 < j) : Pieces Q (Dirty S) (startPos S j) 0 (S.drop j).flatten := by
  by_cases hn : j < S.length
  · rw [List.drop_eq_getElem_cons hn,List.flatten_cons]
    have hnext := start_next S j hn
    by_cases last : j+1=S.length
    · obtain ⟨ℓ,r,hℓ,hend⟩ := hS.2.2.2.2.2
      have hw : S[j]=qpow Q r++frag Q 0 ℓ := by
        rw [List.getLast?_eq_getElem?,show S.length-1=j by omega, List.getElem?_eq_getElem hn] at hend
        exact Option.some.inj hend
      have hzero : (S.drop (j+1)).flatten=[] := by simp [last]
      rw [hzero]
      exact .clean (by rw [hw]; exact spells_final Q ℓ r hℓ.le) rfl (.nil _ _)
    · have hlt : j+1 < S.length := by omega
      have hrest := pieces_tail hS (j+1) (by omega)
      rw [hnext] at hrest
      rcases Nat.even_or_odd j with even|odd
      · obtain ⟨r,hw⟩ := hS.2.2.2.1 j hn hj hlt even
        exact .clean (by rw [hw]; exact spells_power Q r) (by simp [hw,power_length]) hrest
      · apply Pieces.dirty (hS.2.2.2.2.1 j hn hj hlt odd) _ hrest
        intro i hi
        exact ⟨j,hj,hlt,odd,by omega,by rw [endPos,hnext]; omega⟩
  · rw [List.drop_eq_nil_of_le (by omega)]
    exact .nil _ _
termination_by S.length-j

private theorem decomp_period {Q X : List ℕ} {S : List (List ℕ)} (hS : IsQDecomp Q X S)
    (p : ℕ) (hp : p+Q.length < X.length)
    (clean : ∀ i, p ≤ i → i ≤ p+Q.length → ¬Dirty S i) : X[p+Q.length]?=X[p]? := by
  have hn := List.length_pos_iff.mpr hS.1
  obtain ⟨i,r,hi,hb⟩ := hS.2.2.1
  have hfirst : S[0]=frag Q i Q.length++qpow Q r := by
    simpa only [List.head?_eq_getElem?,List.getElem?_eq_getElem hn,Option.some.injEq] using hb
  obtain ⟨hspell,hend⟩ := spells_initial Q i r hi
  rw [←hfirst] at hspell hend
  have H := pieces_tail hS 1 (by decide)
  have he : startPos S 1=0+(S[0]).length := by simpa [startPos] using start_next S 0 hn
  rw [he] at H
  have pieces : Pieces Q (Dirty S) 0 i X := by
    have HX : X=S[0]++(S.drop 1).flatten := by
      rw [←hS.2.1]; conv_lhs => rw [show S=S.drop 0 by simp,List.drop_eq_getElem_cons hn,List.flatten_cons]
    rw [HX]; exact .clean hspell (by simpa only [Nat.zero_mod] using hend) H
  exact piece_period pieces p hp (by simpa only [Nat.zero_add] using clean)

private theorem dirt_between {Q X : List ℕ} {S : List (List ℕ)} {k : ℕ} (hS : IsQDecomp Q X S)
    (h0 : qpow Q (4*k) <:+ S.headD []) (ht : qpow Q (4*k) <+: S.getLastD [])
    {x : ℕ} (hd : Dirty S x) :
    4*k*Q.length ≤ x ∧ x+4*k*Q.length < X.length := by
  obtain ⟨j,hj,hl,ho,hx1,hx2⟩ := hd
  have hp := h0.length_le
  have hs := ht.length_le
  rw [power_length] at hp hs
  have hn : 0 < S.length := by omega
  have hfirst : S.headD []=S[0] := by cases S <;> simp_all
  rw [hfirst] at hp
  have h1 := start_mono S (show 1 ≤ j by omega)
  rw [start_next S 0 hn] at h1
  have hzero : startPos S 0=0 := by simp [startPos]
  rw [hzero,Nat.zero_add] at h1
  have hlast : S.length-1 < S.length := by omega
  have hend : S.getLastD []=S[S.length-1] := by simp [List.getLast?_eq_getElem?,List.getElem?_eq_getElem hlast]
  rw [hend] at hs
  have h2 := start_mono S (show j+1 ≤ S.length-1 by omega)
  have h3 := start_next S (S.length-1) hlast
  rw [show S.length-1+1=S.length by omega] at h3
  have hfull : startPos S S.length=X.length := by simp [startPos,←hS.2.1]
  rw [hfull] at h3
  change x < startPos S (j+1) at hx2
  omega
private def mis (a b : Option ℕ) : ℕ := if a=b then 0 else 1

private theorem hamming_sum (X Y : List ℕ) (hl : X.length=Y.length) :
    HammingSumset729.Approximation.distance X Y =
      ∑ i ∈ Finset.range X.length, mis X[i]? Y[i]? := by
  induction X generalizing Y with
  | nil => simp [HammingSumset729.Approximation.distance]
  | cons x X ih =>
    cases Y with
    | nil => simp at hl
    | cons y Y =>
      have hlen : X.length=Y.length := by simpa using hl
      rw [List.length_cons,Finset.sum_range_succ']
      by_cases h : x=y <;>
        simp [HammingSumset729.Approximation.distance,mis,h,List.zip_cons_cons,Nat.add_comm] at ih ⊢ <;>
        simpa [h] using ih Y hlen

private def bad (X Y : List ℕ) : Finset ℕ := (Finset.range X.length).filter fun i => X[i]?≠Y[i]?

private theorem card_bad (X Y : List ℕ) (hl : X.length=Y.length) :
    (bad X Y).card = HammingSumset729.Approximation.distance X Y := by
  classical
  rw [hamming_sum X Y hl]
  simpa only [bad,mis,ne_eq,ite_not,Nat.cast_id] using
    Finset.natCast_card_filter (R:=ℕ) (fun i : ℕ => X[i]?≠Y[i]?) (Finset.range X.length)

private def Near (D : ℕ→Prop) (i r : ℕ) := ∃ x, D x ∧ i ≤ x+r ∧ x ≤ i+r

private theorem near_mono {D : ℕ→Prop} {i r s : ℕ} (h : Near D i r) (hs : r ≤ s) : Near D i s := by
  obtain ⟨x,hx,h1,h2⟩ := h
  exact ⟨x,hx,by omega,by omega⟩

private theorem near_right {D : ℕ→Prop} {i r : ℕ} (h : Near D i r) (q : ℕ) : Near D (i+q) (r+q) := by
  obtain ⟨x,hx,h1,h2⟩ := h
  exact ⟨x,hx,by omega,by omega⟩

private theorem near_left {D : ℕ→Prop} {i r q : ℕ} (h : Near D (i+q) r) : Near D i (r+q) := by
  obtain ⟨x,hx,h1,h2⟩ := h
  exact ⟨x,hx,by omega,by omega⟩

/-- Among k+1 disjoint bands of radii, at least one contains no mismatch.
Across its midpoint a shift of q cannot change sides at a mismatching position. -/
private theorem empty_band (D : ℕ→Prop) (B : Finset ℕ) (k q : ℕ) (hk : B.card ≤ k) :
    ∃ t ≤ k, ∀ i∈B, Near D i (2*t*q+2*q) → Near D i (2*t*q) := by
  classical
  by_contra! H
  have pick (t : Fin (k+1)) :
      ∃ i : B, Near D i (2*t.val*q+2*q) ∧ ¬Near D i (2*t.val*q) := by
    obtain ⟨i,hi,h1,h2⟩ := H t.val (by omega)
    exact ⟨⟨i,hi⟩,h1,h2⟩
  choose g hg using pick
  have distinct (t u : Fin (k+1)) (h : t.val < u.val) : g t ≠ g u := by
    intro he
    have Hle : 2*t.val*q+2*q ≤ 2*u.val*q := by
      have hh := Nat.mul_le_mul_right q (show 2*t.val+2 ≤ 2*u.val by omega)
      simpa only [Nat.add_mul] using hh
    have n := near_mono (hg t).1 Hle
    rw [he] at n
    exact (hg u).2 n
  have inj : Function.Injective g := by
    intro t u he
    apply Fin.ext
    by_contra h
    rcases lt_or_gt_of_ne h with h|h
    · exact distinct t u h he
    · exact distinct u t h he.symm
  have hh := Fintype.card_le_of_injective g inj
  simp at hh; omega

private theorem separated {Xs Ys : List (List ℕ)} {d x y : ℕ} (far : IsFar d Xs Ys)
    (hx : Dirty Xs x) (hy : Dirty Ys y) (h1 : x ≤ y+12*d) (h2 : y ≤ x+12*d) : False := by
  obtain ⟨i,hi,hi',hoi,hxs,hxe⟩ := hx
  obtain ⟨j,hj,hj',hoj,hys,hye⟩ := hy
  apply far i j hi hi' hoi hj hj' hoj y
  have hleft : (startPos Xs i : ℤ) ≤ (y:ℤ)+12*(d:ℤ) := by exact_mod_cast hxs.trans h1
  have hright : (y:ℤ) < (endPos Xs i : ℤ)+12*(d:ℤ) := by
    exact_mod_cast (show y < endPos Xs i + 12*d by omega)
  exact ⟨by linarith,hright,by exact_mod_cast hys,by exact_mod_cast hye⟩

private theorem sum_shift_window (f : ℕ → ℕ) (n q : ℕ)
    (hleft : ∀ i < q, f i=0) (hright : ∀ i, n ≤ i → f i=0) :
    (∑ i ∈ Finset.range n, f (i+q)) = ∑ i ∈ Finset.range n, f i := by
  have H := Finset.sum_range_add f q n
  have K := Finset.sum_range_add f n q
  rw [Nat.add_comm n q] at K
  rw [Finset.sum_eq_zero (fun i hi => hleft i (Finset.mem_range.mp hi)),Nat.zero_add] at H
  rw [Finset.sum_eq_zero (fun i _ => hright (n+i) (by omega)),Nat.add_zero] at K
  simpa only [Nat.add_comm q] using H.symm.trans K
private theorem shifted_word (X : List ℕ) (q : ℕ) (hq : q ≤ X.length) :
    (shiftQ X q).length=X.length ∧ ∀ i < X.length,
    (shiftQ X q)[i]? = if i+q < X.length then X[i+q]? else X[i]? := by
  have H : shiftQ X q = X.drop q ++ X.drop (X.length-q) := by
    have take_tail (a : ℕ) : frag X a X.length=X.drop a := by
      unfold frag
      exact List.take_of_length_le (by simp)
    rw [shiftQ,take_tail,take_tail]
  rw [H]
  constructor
  · simp
  · intro i hi
    by_cases h : i+q < X.length
    · rw [if_pos h,List.getElem?_append_left (by simp; omega),List.getElem?_drop,Nat.add_comm]
    · rw [if_neg h,List.getElem?_append_right (by simp; omega),List.getElem?_drop,List.length_drop]
      rw [show X.length-q+(i-(X.length-q))=i by omega]
theorem solution (k : ℕ) (hk : 1 ≤ k) (X Y : List ℕ) (hXY : X.length = Y.length)
    (hH : HammingSumset729.Approximation.distance X Y ≤ k)
    (Q : List ℕ) (hQ : Primitive Q) (Xs Ys : List (List ℕ))
    (hXs : IsQDecomp Q X Xs) (hYs : IsQDecomp Q Y Ys)
    (h0 : qpow Q (4 * k) <:+ Xs.headD []) (ht : qpow Q (4 * k) <+: Xs.getLastD [])
    (hfar : IsFar (k * Q.length) Xs Ys) :
    HammingSumset729.Approximation.distance (shiftQ X Q.length) Y =
      HammingSumset729.Approximation.distance X Y := by
  classical
  let q := Q.length
  have hq : 0 < q := List.length_pos_iff.mpr hQ.1
  have hhead : (Xs.headD []).length ≤ X.length := by
    rw [←hXs.2.1]; cases Xs <;> simp
  have full : 4*k*q ≤ X.length := by simpa only [power_length] using h0.length_le.trans hhead
  have hqn : q ≤ X.length := (by
    have := Nat.mul_le_mul_right q (show 1 ≤ 4*k by omega)
    simp only [Nat.one_mul] at this; omega)
  obtain ⟨hl,shift⟩ := shifted_word X q hqn
  obtain ⟨t,htk,band⟩ := empty_band (Dirty Xs) (bad X Y) k q (by rw [card_bad X Y hXY]; exact hH)
  let lo := 2*t*q
  let R := lo+q
  have hr : R+q ≤ 4*k*q := by
    have := Nat.mul_le_mul_right q (show 2*t+2 ≤ 4*k by omega)
    dsimp [R,lo]; simp only [Nat.add_mul] at this; omega
  have hfarR : R+q ≤ 12*(k*q) := by
    have := Nat.mul_le_mul_right q (show 4*k ≤ 12*k by omega)
    rw [←Nat.mul_assoc]; exact hr.trans this
  let d := fun (i : ℕ) => mis X[i]? Y[i]?
  let A := fun (i : ℕ) => if Near (Dirty Xs) i R then d i else 0
  have hleft (i : ℕ) (hi : i < q) : ¬Near (Dirty Xs) i R := by
    rintro ⟨x,hx,h1,h2⟩
    have hx' := (dirt_between hXs h0 ht hx).1
    change 4*k*q ≤ x at hx'; omega
  have htail (i : ℕ) (hi : X.length ≤ i+q) : ¬Near (Dirty Xs) i R := by
    rintro ⟨x,hx,h1,h2⟩
    have hx' := (dirt_between hXs h0 ht hx).2
    change x+4*k*q < X.length at hx'; omega
  have zeroLeft : ∀ i < q, A i=0 := by intro i hi; simp [A,hleft i hi]
  have zeroRight : ∀ i, X.length ≤ i → A i=0 := by intro i hi; simp [A,htail i (by omega)]
  have linked (i : ℕ) (hi : i+q < X.length) :
      A (i+q) = if Near (Dirty Xs) i R then d (i+q) else 0 := by
    by_cases eq : X[i+q]?=Y[i+q]?
    · simp [A,d,mis,eq]
    · have hB : i+q ∈ bad X Y := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi,eq⟩
      have hh : Near (Dirty Xs) i R ↔ Near (Dirty Xs) (i+q) R := by
        constructor
        · intro H
          have big := near_right H q
          have K := band (i+q) hB (by simpa only [R,lo,←Nat.add_assoc,two_mul] using big)
          exact near_mono K (show lo ≤ R by dsimp [R];omega)
        · intro H
          have K := band (i+q) hB (near_mono H (by dsimp [R,lo]; omega))
          exact near_left K
      simp only [A,←hh]
  have edge (i : ℕ) (hi : i < X.length) :
      mis (shiftQ X q)[i]? Y[i]? + A i = d i + A (i+q) := by
    rw [shift i hi]
    by_cases hiq : i+q < X.length
    · rw [if_pos hiq,linked i hiq]
      by_cases inside : Near (Dirty Xs) i R
      · obtain ⟨x,hx,h1,h2⟩ := inside
        have hfree : ∀ y, i ≤ y → y ≤ i+q → ¬Dirty Ys y := by
          intro y hy hy' dirty
          exact separated hfar hx dirty (by change x ≤ y+12*(k*q); omega) (by change y ≤ x+12*(k*q); omega)
        have hY := decomp_period hYs i (by simpa only [←hXY] using hiq) hfree
        have Hnear : Near (Dirty Xs) i R := ⟨x,hx,h1,h2⟩
        simp only [A,if_pos Hnear,d]
        change mis X[i+q]? Y[i]?+mis X[i]? Y[i]? = mis X[i]? Y[i]?+mis X[i+q]? Y[i+q]?
        rw [show Y[i+q]?=Y[i]? from hY,Nat.add_comm]
      · have hfree : ∀ x, i ≤ x → x ≤ i+q → ¬Dirty Xs x := by
          intro x hx hx' dirty
          exact inside ⟨x,dirty,by omega,by dsimp [R]; omega⟩
        have hX := decomp_period hXs i hiq hfree
        rw [show X[i+q]?=X[i]? from hX]
        simp only [A,if_neg inside,d]
    · rw [if_neg hiq,zeroRight (i+q) (by omega)]
      simp only [A,if_neg (htail i (by omega)),d]
  have all := Finset.sum_congr rfl (fun i (hi : i∈Finset.range X.length) => edge i (Finset.mem_range.mp hi))
  simp only [Finset.sum_add_distrib] at all
  rw [sum_shift_window A X.length q zeroLeft zeroRight] at all
  rw [hamming_sum _ _ (hl.trans hXY),hl,hamming_sum _ _ hXY]
  exact Nat.add_right_cancel all
