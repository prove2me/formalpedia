-- Prove2me | solution 1 for P06HornAffineSourceBound
-- status  : ACCEPTED   (prove)
-- author  : @hao jia
-- created : 2026-12-12T05:31:47.962703+00:00
-- url     : https://prove2.me/submissions/dc39f529-0e26-46f2-99d9-13e202f92388

import Definitions.hex_b9.hex_85.Def_P06HornAffine
namespace P06HornAffine
open MvPolynomial
noncomputable section
variable {n d k l : Nat} {H : Horn n} {A : Rows n} {p q : Poly n}

theorem twiceP (p : Poly n) : p+p = 0 := by
  have h : (2 : Poly n) = 0 := by
    have he := congrArg (MvPolynomial.C (σ:=Fin n)) (by decide : (1:ZMod 2) + 1 = 0)
    rw [map_add,map_one,map_zero,one_add_one_eq_two] at he
    exact he
  rw [← two_mul,h,zero_mul]

theorem cert.zero (H : Horn n) (A : Rows n) (d k : Nat) : cert H A d k 0 :=
  ⟨[],by simp,by simp,by simp⟩

theorem cert.raise (h : cert H A d k p) (hl : k ≤ l) : cert H A d l p := by
  obtain ⟨L,hL,ha,he⟩ := h; exact ⟨L,hL.trans hl,ha,he⟩

theorem cert.add (h : cert H A d k p) (h' : cert H A d l q) : cert H A d (k+l) (p+q) := by
  obtain ⟨L,hL,ha,he⟩ := h; obtain ⟨R,hR,hb,hf⟩ := h'
  refine ⟨L++R,by rw [List.length_append]; omega,?_,?_⟩
  · intro x hx; exact (List.mem_append.mp hx).elim (ha x) (hb x)
  · rw [List.map_append,List.sum_append,he,hf]

theorem monomial_cert (w : List (Fin n)) (hw : w.length+1 ≤ d) (hs : allowed H A q) :
    cert H A d 1 (mono w * q) := by
  refine ⟨[(w,q)],by simp,?_,by simp⟩
  intro t ht
  rw [List.mem_singleton] at ht; subst t; exact ⟨hw,hs⟩

theorem word_cert (s : Support n) (hd : n+1 ≤ d) (hs : allowed H A q) : cert H A d 1 (wordPoly s * q) := by
  have hc : s.card ≤ n := by simpa using Finset.card_le_univ s
  have h := monomial_cert s.toList (by simp; omega : s.toList.length+1 ≤ d) hs
  simpa [mono,wordPoly] using h

/-- Split a squarefree word into its rule body and residual support. -/
theorem wordPoly_sdiff {n : Nat} (b s : Support n) (h : b ⊆ s) :
    wordPoly s = wordPoly (s \ b) * wordPoly b := by
  simpa [wordPoly] using
    (Finset.prod_sdiff (s₁ := b) (s₂ := s)
      (f := fun i : Fin n => MvPolynomial.X i) h).symm

/-- A satisfied negative body removes a word using the actual negative source. -/
theorem negative_step {n : Nat} (b s : Support n) (hb : b ⊆ s) :
    wordPoly s =
      wordPoly (s \ b) * hornSource ⟨b, none, by intro i hi; cases hi⟩ := by
  rw [wordPoly_sdiff b s hb]
  rfl

/-- The exact forward Horn telescoping identity; its multiplier is the residual word. -/
theorem forward_step {n : Nat} (b s : Support n) (v : Fin n)
    (hb : b ⊆ s) (hv : v ∉ s) :
    wordPoly s + wordPoly (insert v s) =
      wordPoly (s \ b) * hornSource ⟨b, some v, by
        intro i hi
        simp at hi
        subst i
        exact fun hbs => hv (hb hbs)⟩ := by
  rw [wordPoly_sdiff b s hb]
  have hvb : v ∉ b := fun h => hv (hb h)
  have hset : insert v s \ b = insert v (s \ b) := by
    ext x
    by_cases hx : x = v
    · subst x
      simp [hvb]
    · simp [hx]
  rw [wordPoly_sdiff b (insert v s)
    (Finset.Subset.trans hb (Finset.subset_insert v s))]
  rw [hset]
  simp only [wordPoly, hornSource]
  have hvr : v ∉ s \ b := by
    intro h
    exact hv (Finset.mem_sdiff.mp h).1
  rw [Finset.prod_insert hvr]
  ring

theorem closed_step (H : Horn n) (A : Rows n) (hd : n+1 ≤ d) (s : Support n) :
    ∃ t : Option (Support n), (∀ c ∈ t, closed H c) ∧ cert H A d (n-s.card+1)
      (wordPoly s + (t.map wordPoly).getD 0) := by
  by_cases h : closed H s
  · refine ⟨some s, by simpa using h, ?_⟩
    change cert _ _ _ _ (wordPoly s + wordPoly s)
    rw [twiceP]; exact cert.zero _ _ _ _
  unfold closed at h
  obtain ⟨r,hr⟩ := Classical.not_forall.mp h
  have hm : r ∈ H := Classical.byContradiction (fun hn => hr fun h' => (hn h').elim)
  have hn : ¬ruleSatisfied r s := fun t => hr (fun _ => t)
  have hb : r.body ⊆ s := Classical.byContradiction (fun hn' => hn (fun t => (hn' t).elim))
  have ha : allowed H A (hornSource r) := .inl ⟨r,hm,rfl⟩
  have hcert := word_cert (s \ r.body) hd ha
  rcases r with ⟨b,(_|v),hrule⟩
  · refine ⟨none,by simp,?_⟩
    change cert H A d _ (wordPoly s + 0)
    rw [add_zero,negative_step b s hb]; exact hcert.raise (by omega)
  · have hv : v ∉ s := fun h' => hn (fun _ => h')
    have hc : (insert v s).card = s.card + 1 := Finset.card_insert_of_notMem hv
    have hc' : (insert v s).card ≤ n := by simpa using Finset.card_le_univ (insert v s)
    obtain ⟨t,ht,hs⟩ := closed_step H A hd (insert v s)
    refine ⟨t,ht,?_⟩
    have ha' : cert H A d 1 (wordPoly s + wordPoly (insert v s)) := by
      rw [forward_step b s v hb hv]; exact hcert
    have hj := ha'.add hs
    rw [add_assoc,← add_assoc (wordPoly (insert v s)),twiceP,zero_add] at hj
    exact hj.raise (by omega)
termination_by n-s.card
decreasing_by omega

theorem cert.raiseD (h : cert H A d k p) (hd : d ≤ l) : cert H A l k p := by
  obtain ⟨L,hL,hc,he⟩ := h
  exact ⟨L,hL,fun t ht => ⟨(hc t ht).1.trans hd,(hc t ht).2⟩,he⟩

theorem normalize (H : Horn n) (A : Rows n) (w : List (Fin n)) :
    ∃ s : Support n, cert H A (n+1+w.length) w.length (mono w + wordPoly s) := by
  induction w with
  | nil =>
    refine ⟨∅,?_⟩
    have hz : mono ([] : List (Fin n)) + wordPoly ∅ = 0 := by simpa [mono,wordPoly] using twiceP (1 : Poly n)
    rw [hz]; exact cert.zero _ _ _ _
  | cons i w ih =>
    obtain ⟨s,hs⟩ := ih
    have hd' : n+1 ≤ n+1+(i::w).length := by omega
    have ho : cert H A (n+1+(i::w).length) w.length (MvPolynomial.X i * (mono w + wordPoly s)) := by
      obtain ⟨L,hL,hc,he⟩ := hs
      refine ⟨L.map (fun t => (i::t.1,t.2)),by simpa,?_,?_⟩
      · intro t ht
        obtain ⟨v,hv,rfl⟩ := List.mem_map.mp ht
        exact ⟨by have := (hc _ hv).1; simp; omega,(hc _ hv).2⟩
      · rw [← he,List.map_map]
        clear he hc hL
        induction L with
        | nil => simp
        | cons a L ih =>
          simp only [List.map_cons,List.sum_cons,mul_add,ih]
          simp [mono,mul_assoc]
    rw [mul_add,show MvPolynomial.X i * mono w = mono (i::w) by simp [mono]] at ho
    by_cases hi : i ∈ s
    · refine ⟨s,?_⟩
      have hx : wordPoly s = wordPoly (s.erase i) * MvPolynomial.X i := by
        unfold wordPoly; exact (Finset.prod_erase_mul _ _ hi).symm
      have he : MvPolynomial.X i * wordPoly s + wordPoly s = wordPoly (s.erase i) * booleanSource i := by
        rw [hx]; unfold booleanSource; ring
      have hh : cert H A (n+1+(i::w).length) 1 (MvPolynomial.X i * wordPoly s + wordPoly s) := by
        rw [he]; exact word_cert _ hd' (.inr (.inr ⟨i,rfl⟩))
      have hh' := ho.add hh
      rw [add_assoc (mono (i::w)),← add_assoc (MvPolynomial.X i * wordPoly s),twiceP,zero_add] at hh'
      exact hh'
    · refine ⟨insert i s,?_⟩
      have hh : wordPoly (insert i s) = MvPolynomial.X i * wordPoly s := Finset.prod_insert hi
      rw [hh]; exact ho.raise (by simp)

end
end P06HornAffine

namespace P06HornAffine
open MvPolynomial
noncomputable section
variable {n d k l r : Nat} {H : Horn n} {A : Rows n} {p : Poly n}

abbrev Words (n : Nat) := List (List (Fin n))
def total (ws : Words n) := (ws.map mono).sum

def rowsum (S : Finset (Support n)) := ∑ s ∈ S, wordPoly s

theorem push_closed (H : Horn n) (S : Finset (Support n)) (hs : ∀ t ∈ S, closed H t)
    (c : Option (Support n)) (hc : ∀ t ∈ c, closed H t) :
    ∃ T : Finset (Support n), (∀ t ∈ T, closed H t) ∧ rowsum T = (c.map wordPoly).getD 0 + rowsum S := by
  cases c with
  | none => exact ⟨S,hs,by simp⟩
  | some t =>
    by_cases ht : t ∈ S
    · refine ⟨S.erase t,fun i hi => hs i (Finset.mem_erase.mp hi).2,?_⟩
      have he : wordPoly t + rowsum (S.erase t) = rowsum S := Finset.add_sum_erase _ _ ht
      change _ = wordPoly t + rowsum S
      rw [← he,← add_assoc,twiceP,zero_add]
    · refine ⟨insert t S,?_,?_⟩
      · intro i hi
        rcases Finset.mem_insert.mp hi with rfl|hi
        · exact hc i (by simp)
        · exact hs _ hi
      · exact Finset.sum_insert ht

theorem reduce_all (H : Horn n) (r : Nat) (ws : Words n) (hw : ∀ w ∈ ws, w.length ≤ r) :
    ∃ S : Finset (Support n), (∀ t ∈ S, closed H t) ∧
      cert H [] (n+1+r) ((r+n+1)*ws.length) (total ws + rowsum S) := by
  induction ws with
  | nil =>
    refine ⟨∅,by simp,?_⟩
    simp only [total,rowsum,List.map_nil,List.sum_nil,Finset.sum_empty,zero_add]
    exact cert.zero _ _ _ _
  | cons w ws ih =>
    obtain ⟨S,hs,hred⟩ := ih (fun v hv => hw v (by simp [hv]))
    have hl := hw w (by simp)
    obtain ⟨s,h₁⟩ := normalize H [] w
    obtain ⟨c,hc,h₂⟩ := closed_step H [] (by omega : n+1 ≤ n+1+r) s
    obtain ⟨T,ht,he⟩ := push_closed H S hs c hc
    refine ⟨T,ht,?_⟩
    have eq := (((h₁.raiseD (by omega : n+1+w.length ≤ n+1+r)).add h₂).add hred)
    rw [add_assoc (mono w),← add_assoc (wordPoly s),twiceP,zero_add] at eq
    rw [he,show total (w::ws) = mono w + total ws from List.sum_cons,add_add_add_comm]
    exact eq.raise (by rw [List.length_cons,Nat.mul_succ]; omega)

theorem eval_word (s t : Support n) :
    eval (point s) (wordPoly t) = (if t ⊆ s then 1 else 0) := by
  classical
  simp only [wordPoly,map_prod,eval_X]
  split
  · rename_i h
    exact Finset.prod_eq_one fun i hi => if_pos (h hi)
  · rename_i h
    have hx : ∃ i ∈ t, i ∉ s := by
      apply Classical.byContradiction; intro no
      exact h fun i hi => Classical.byContradiction (fun hu => no ⟨i,hi,hu⟩)
    obtain ⟨i,hi,hn⟩ := hx
    exact Finset.prod_eq_zero hi (if_neg hn)

theorem horn_zero (s : Support n) (hs : closed H s) (g : Poly n) (ha : allowed H [] g) :
    eval (point s) g = 0 := by
  rcases ha with ⟨rule,hr,rfl⟩|⟨_,ha,_⟩|⟨i,rfl⟩
  · have ht := hs rule hr
    rcases rule with ⟨b,(_|v),hn⟩
    · have h : ¬ b ⊆ s := fun h => ht h
      simp [hornSource,eval_word,h]
    · by_cases h : b ⊆ s
      · have hv : v ∈ s := ht h
        simp [hornSource,eval_word,h,point,hv]; decide
      · simp [hornSource,eval_word,h]
  · contradiction
  · by_cases h : i ∈ s <;> simp [booleanSource,point,h]
    decide

theorem cert.horn_eval (hp : cert H [] d k p) (s : Support n) (hs : closed H s) : eval (point s) p = 0 := by
  obtain ⟨L,hL,ha,rfl⟩ := hp
  clear hL
  induction L with
  | nil => simp
  | cons t L ih =>
    rw [List.map_cons,List.sum_cons,map_add,map_mul,horn_zero s hs t.2 (ha _ (by simp)).2,
        mul_zero,zero_add]
    exact ih fun x hx => ha _ (by simp [hx])

theorem independent (S : Finset (Support n)) (hs : ∀ t ∈ S, closed H t)
    (hz : ∀ t, closed H t → eval (point t) (rowsum S) = 0) : S = ∅ := by
  classical
  by_cases h : S = ∅
  · exact h
  obtain ⟨t,ht,hmin⟩ := Finset.exists_min_image S Finset.card (Finset.nonempty_iff_ne_empty.mpr h)
  have he := hz t (hs _ ht)
  unfold rowsum at he
  rw [map_sum,Finset.sum_eq_single_of_mem t ht,eval_word,if_pos (Finset.Subset.refl _)] at he
  · exact (one_ne_zero he).elim
  · intro b hb hne
    rw [eval_word,if_neg]
    intro hsub
    exact hne (Finset.eq_of_subset_of_card_le hsub (hmin b hb))

theorem horn_combination (H : Horn n) (A : Rows n) (r : Nat) (ws : Words n)
    (hw : ∀ w ∈ ws, w.length ≤ r) (hz : ∀ t, closed H t → eval (point t) (total ws) = 0) :
    cert H A (n+1+r) ((r+n+1)*ws.length) (total ws) := by
  obtain ⟨S,hs,hred⟩ := reduce_all H r ws hw
  have he : S = ∅ := independent S hs (by
    intro t ht
    have h := hred.horn_eval t ht
    rwa [map_add,hz t ht,zero_add] at h)
  subst S
  rw [show rowsum (∅ : Finset (Support n)) = 0 by simp [rowsum],add_zero] at hred
  obtain ⟨L,hL,ha,he⟩ := hred
  refine ⟨L,hL,?_,he⟩
  intro w hw
  obtain ⟨hd,hh⟩ := ha w hw
  refine ⟨hd,?_⟩
  rcases hh with h|⟨_,h,_⟩|h
  · exact .inl h
  · contradiction
  · exact .inr (.inr h)
end
end P06HornAffine

namespace P06HornAffine
open MvPolynomial
noncomputable section
variable {n d k : Nat} {H : Horn n} {A : Rows n}

def letters (a : AffineRow n) : Words n :=
  (if a.rhs then [] else [[]]) ++ a.support.toList.map fun i => [i]

theorem letters_total (a : AffineRow n) : total (letters a) = 1 + affineSource a := by
  cases h : a.rhs <;> simp [letters,total,affineSource,h,mono,Function.comp_def,← add_assoc,twiceP]

theorem letters_cost (a : AffineRow n) :
    (letters a).length ≤ n+1 ∧ ∀ w ∈ letters a, w.length ≤ 1 := by
  have hc : a.support.card ≤ n := by simpa using Finset.card_le_univ a.support
  constructor
  · cases h : a.rhs <;> simp [letters,h] <;> omega
  · intro w hw
    rw [letters,List.mem_append] at hw
    rcases hw with hw|hw
    · cases h : a.rhs <;> simp [h] at hw
      subst w; simp
    · obtain ⟨_,_,rfl⟩ := List.mem_map.mp hw; exact le_rfl

def product (p q : Words n) : Words n := p.flatMap fun w => q.map (w ++ ·)

theorem prod_total (p q : Words n) : total (product p q) = total p * total q := by
  have h (w : List (Fin n)) : total (q.map (w ++ ·)) = mono w * total q := by
    induction q with
    | nil => simp [total]
    | cons v q ih =>
      change mono (w++v) + total (q.map (w ++ ·)) = mono w * (mono v + total q)
      rw [ih,mul_add]; simp [mono]
  induction p with
  | nil => simp [product,total]
  | cons w p ih =>
    have cat (u v : Words n) : total (u++v) = total u + total v := by simp [total]
    change total (q.map (w ++ ·) ++ product p q) = (mono w + total p)*total q
    rw [cat,h,ih,add_mul]

theorem product_length (p q : Words n) : (product p q).length = p.length*q.length := by
  induction p with
  | nil => simp [product]
  | cons w p ih =>
    change (q.map (w ++ ·) ++ product p q).length = p.length.succ*q.length
    rw [List.length_append,List.length_map,ih,Nat.succ_mul,Nat.add_comm]

def expansion : Rows n → Words n
  | [] => [[]]
  | a::as => product (expansion as) (letters a)

theorem costs (B : Rows n) :
    (expansion B).length ≤ (n+1)^B.length ∧ ∀ w ∈ expansion B, w.length ≤ B.length := by
  induction B with
  | nil => simp [expansion]
  | cons a B ih =>
    obtain ⟨h,h'⟩ := letters_cost a
    constructor
    · rw [expansion,product_length,List.length_cons,pow_succ]
      exact Nat.mul_le_mul ih.1 h
    · intro w hw
      obtain ⟨u,hu,hmap⟩ := List.mem_flatMap.mp hw
      obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hmap
      rw [List.length_append,List.length_cons]
      exact Nat.add_le_add (ih.2 u hu) (h' v hv)

theorem hit_affine (a : AffineRow n) (ha : a ∈ A) (ws : Words n) (hw : ∀ w ∈ ws, w.length+1 ≤ d) :
    cert H A d ws.length (total ws * affineSource a) := by
  induction ws with
  | nil => simp [total]; exact cert.zero _ _ _ _
  | cons w ws ih =>
    have hh := monomial_cert (H:=H) w (hw w (by simp)) (Or.inr (Or.inl ⟨a,ha,rfl⟩) : allowed H A (affineSource a))
    have hl := ih (fun t ht => hw t (by simp [ht]))
    change cert _ _ _ (ws.length+1) ((mono w + total ws) * affineSource a)
    rw [add_mul,add_comm (mono w * _)]
    exact hl.add hh

theorem affine_combo (B : Rows n) (hB : ∀ a ∈ B, a ∈ A) (hd : B.length ≤ d) :
    cert H A d (B.length*(n+1)^B.length) (1+total (expansion B)) := by
  induction B with
  | nil =>
    rw [show total (expansion ([] : Rows n)) = 1 by simp [expansion,total,mono],twiceP]
    exact cert.zero _ _ _ _
  | cons a B ih =>
    obtain ⟨hc,hw⟩ := costs B
    simp only [List.length_cons] at hd ⊢
    have h1 := ih (fun i hi => hB i (by simp [hi])) (by omega)
    have h2 := hit_affine (H:=H) a (hB a (by simp)) (expansion B)
      (fun w hm => (Nat.succ_le_succ (hw w hm)).trans hd)
    rw [expansion,prod_total,letters_total,mul_add,mul_one,← add_assoc]
    have hx : (n+1)^B.length ≤ (n+1)^(B.length+1) := by
      rw [pow_succ]; exact Nat.le_mul_of_pos_right _ (by omega)
    apply (h1.add h2).raise
    rw [Nat.succ_mul]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ hx) (hc.trans hx)

theorem indicator_zero (B : Rows n) (s : Support n) (h : ¬accepts B s) :
    eval (point s) (total (expansion B)) = 0 := by
  induction B with
  | nil => exact (h (by simp [accepts])).elim
  | cons a B ih =>
    rw [expansion,prod_total,letters_total,map_mul,map_add,map_one]
    by_cases z : eval (point s) (affineSource a) = 0
    · have hz : ¬accepts B s := by
        intro hb; apply h; intro t ht
        rcases List.mem_cons.mp ht with rfl|ht
        · exact z
        · exact hb _ ht
      rw [ih hz,zero_mul]
    · have he : ∀ b : ZMod 2, b ≠ 0 → 1+b = 0 := by decide +kernel
      rw [he _ z,mul_zero]

end
end P06HornAffine

theorem solution : ∀ (n : Nat) (H : P06HornAffine.Horn n) (A B : P06HornAffine.Rows n),
    P06HornAffine.Basis A B → P06HornAffine.Inconsistent H A →
    P06HornAffine.cert H A (n+1+B.length) ((B.length+n+1+B.length)*(n+1)^B.length) 1 := by
  intro n H A B hB h
  have hzero := fun (s : P06HornAffine.Support n) (hs : P06HornAffine.closed H s) =>
    P06HornAffine.indicator_zero B s (fun hb => h s hs (hB.2 s hb))
  have h1 := P06HornAffine.horn_combination H A B.length _ (P06HornAffine.costs B).2 hzero
  have h2 := P06HornAffine.affine_combo (H:=H) B hB.1 (by omega : B.length ≤ n+1+B.length)
  have he := h2.add h1
  rw [add_assoc (1 : P06HornAffine.Poly n),P06HornAffine.twiceP,add_zero] at he
  apply he.raise
  rw [Nat.add_mul (B.length+n+1) B.length, Nat.add_comm (B.length * _)]
  exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (P06HornAffine.costs B).1) _
