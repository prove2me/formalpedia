-- Prove2me | solution 1 for EnumeratingComplexity224.Dichotomy.history_computable
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T22:04:47.207022+00:00
-- url     : https://prove2.me/submissions/d508d6ec-85f1-4a37-bc9c-a812bdbf9dd0

import Theorems.hex_ce.hex_8f.Thm_EnumeratingComplexity224_Dichotomy_stage_primrec

open EnumeratingComplexity224.Dichotomy

namespace EC224F

abbrev SS := List ℕ × Bool × Bool × Bool
abbrev STab := List (Word × SS)

def srt (F : Finset ℕ) : List ℕ := F.sort (· ≤ ·)
def cv (s : SlowState) : SS := (srt s.1, s.2)
def cvT (b : Table) : STab := b.map (fun r => (r.1, cv r.2))

theorem srt_sortedLT (F : Finset ℕ) : (srt F).SortedLT := Finset.sortedLT_sort F

theorem mem_srt {F : Finset ℕ} {x : ℕ} : x ∈ srt F ↔ x ∈ F := Finset.mem_sort _

theorem srt_eq_of {F : Finset ℕ} {L : List ℕ} (hL : L.SortedLT) (h : ∀ x, x ∈ L ↔ x ∈ F) :
    srt F = L :=
  (srt_sortedLT F).eq_of_mem_iff hL (fun x => by rw [mem_srt, h])

theorem srt_inj {F G : Finset ℕ} (h : srt F = srt G) : F = G := by
  ext x; rw [← mem_srt, h, mem_srt]

theorem srt_empty : srt ∅ = [] := Finset.sort_empty _

theorem encode_cvT (b : Table) : Encodable.encode b = Encodable.encode (cvT b) := by
  induction b with
  | nil => rfl
  | cons r b ih =>
    simp only [cvT, List.map_cons, Encodable.encode_list_cons] at ih ⊢
    rw [ih]
    rfl

def lookupS (u : Word) (b : STab) : SS :=
  b.foldr (fun r acc => if u = r.1 then r.2 else acc) ([], false, false, false)

theorem lookupS_cvT (u : Word) (b : Table) : lookupS u (cvT b) = cv (lookup u b) := by
  induction b with
  | nil => simp [lookupS, cvT, lookup, cv, srt_empty]
  | cons r b ih =>
    obtain ⟨v, s⟩ := r
    simp only [lookupS, cvT, List.map_cons, List.foldr_cons, lookup] at ih ⊢
    split_ifs <;> simp_all

def stg (M : Machine) (q u : Word) (t : ℕ) : List ℕ := srt (stageOutput M q [] (extend u) t)

def catS (M : Machine) (l t : ℕ) : List (List ℕ) :=
  ((List.range (l + 1)).flatMap words).map (fun q => stg M q [] t)

theorem extend_nil : extend [] = fun _ => false := by
  funext i; simp [extend]

theorem catS_eq (M : Machine) (l t : ℕ) : catS M l t = (catPositions M l t).map srt := by
  simp [catS, catPositions, stg, extend_nil, List.map_map, Function.comp_def]

theorem contains_cat (M : Machine) (l t : ℕ) (F : Finset ℕ) :
    (catPositions M l t).contains F = decide (srt F ∈ catS M l t) := by
  rw [catS_eq]
  have : (srt F ∈ (catPositions M l t).map srt) ↔ F ∈ catPositions M l t := by
    constructor
    · intro h
      obtain ⟨G, hG, hGF⟩ := List.mem_map.1 h
      rw [← srt_inj hGF]; exact hG
    · intro h; exact List.mem_map_of_mem h
  rw [Bool.eq_iff_iff, decide_eq_true_iff, this, List.contains_iff_mem]

theorem fast_eq (p : Machine) (t : ℕ) (u : Word) : srt (fastPosition p t u) = stg p [] u t := rfl

def scatterS (m p : Machine) (l t : ℕ) (old : STab) : STab :=
  (words t).map fun u =>
    (u, if (((lookupS (u.take (t - 1)) old).2.1 &&
          decide ((lookupS (u.take (t - 1)) old).1 ∈ catS m l t)) = true)
        then (stg p [] u t, false, true, false)
        else ((lookupS (u.take (t - 1)) old).1, (lookupS (u.take (t - 1)) old).2.1, false, false))

theorem scatterS_cvT (m p : Machine) (l t : ℕ) (old : Table) :
    scatterS m p l t (cvT old) = cvT (scatterTable m p l t old) := by
  unfold scatterS scatterTable
  conv_rhs => unfold cvT
  rw [List.map_map]
  apply List.map_congr_left
  intro u _
  rw [lookupS_cvT]
  rcases h : lookup (u.take (t - 1)) old with ⟨F, fr, r1, r2⟩
  simp only [Function.comp_apply, cv, frozen, position, contains_cat]
  by_cases hc : srt F ∈ catS m l t <;> cases fr <;> simp [hc, fast_eq, h]

def subL (a b : List ℕ) : Bool := decide (∀ x ∈ a, x ∈ b)

theorem subL_srt (F G : Finset ℕ) : subL (srt F) (srt G) = decide (F ⊆ G) := by
  simp only [subL, mem_srt]; rfl

def eligibleS (p : Machine) (t : ℕ) (F : List ℕ) (row : Word × SS) : Bool :=
  !row.2.2.1 && (subL row.2.1 F && subL F (stg p [] row.1 t))

theorem eligibleS_cv (p : Machine) (t : ℕ) (F : Finset ℕ) (row : Word × SlowState) :
    eligibleS p t (srt F) (row.1, cv row.2) = eligible p t F row := by
  obtain ⟨u, G, fr, r1, r2⟩ := row
  show (!fr && (subL (srt G) (srt F) && subL (srt F) (stg p [] u t))) =
    (!fr && decide (G ⊆ F ∧ F ⊆ fastPosition p t u))
  rw [← fast_eq, subL_srt, subL_srt, Bool.decide_and]

def batchCountS (p : Machine) (t : ℕ) (F : List ℕ) (b : STab) : ℕ :=
  (b.filter (eligibleS p t F)).length

theorem batchCountS_cvT (p : Machine) (t : ℕ) (F : Finset ℕ) (b : Table) :
    batchCountS p t (srt F) (cvT b) = batchCount p t F b := by
  simp only [batchCountS, batchCount, cvT, List.filter_map, List.length_map]
  congr 2
  funext row
  simp [eligibleS_cv]

def collectableS (p : Machine) (k t : ℕ) (F : List ℕ) (b : STab) : Bool :=
  decide (2 ^ t ≤ 2 ^ (k + 2) * batchCountS p t F b)

theorem collectableS_cvT (p : Machine) (k t : ℕ) (F : Finset ℕ) (b : Table) :
    collectableS p k t (srt F) (cvT b) = collectable p k t F b := by
  simp [collectableS, collectable, batchCountS_cvT]

def bitsL (c : ℕ) : List ℕ := (List.range (c + 1)).filter (fun i => c.testBit i)

def unionL (p : Machine) (t : ℕ) : List ℕ :=
  (List.range ((((words t).map (fun u => stg p [] u t)).flatten.foldr max 0) + 1)).filter
    (fun x => decide (x ∈ ((words t).map (fun u => stg p [] u t)).flatten))

def codeL (L : List ℕ) : ℕ := L.foldr (fun x acc => 2 ^ x + acc) 0

def candidatesS (p : Machine) (t : ℕ) : List (List ℕ) :=
  ((List.range (codeL (unionL p t) + 1)).filter (fun c => subL (bitsL c) (unionL p t))).map bitsL

def dec (c : ℕ) : Finset ℕ := (Finset.range (c + 1)).filter (fun i => c.testBit i = true)

theorem sortedLT_filter_range (n : ℕ) (q : ℕ → Bool) : ((List.range n).filter q).SortedLT :=
  List.sortedLT_iff_pairwise.2 ((List.pairwise_lt_range).filter _)

theorem testBit_lt {c i : ℕ} (h : c.testBit i = true) : i < c + 1 := by
  have h1 := Nat.ge_two_pow_of_testBit h
  have h2 := Nat.lt_two_pow_self (n := i)
  omega

theorem bitsL_eq (c : ℕ) : bitsL c = c.bitIndices := by
  apply (sortedLT_filter_range _ _).eq_of_mem_iff Nat.bitIndices_sorted
  intro i
  simp only [bitsL, List.mem_filter, List.mem_range, Nat.mem_bitIndices]
  constructor
  · exact fun h => h.2
  · exact fun h => ⟨testBit_lt h, h⟩

theorem srt_dec (c : ℕ) : srt (dec c) = c.bitIndices := by
  apply srt_eq_of Nat.bitIndices_sorted
  intro i
  simp only [dec, Finset.mem_filter, Finset.mem_range, Nat.mem_bitIndices]
  constructor
  · exact fun h => ⟨testBit_lt h, h⟩
  · exact fun h => h.2

theorem codeL_eq (L : List ℕ) : codeL L = (L.map (fun i => 2 ^ i)).sum := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    simp only [codeL, List.foldr_cons, List.map_cons, List.sum_cons] at ih ⊢
    omega

theorem code_eq (G : Finset ℕ) : finiteSetCode G = codeL (srt G) := by
  unfold srt
  rw [codeL_eq, ← List.sum_toFinset _ (Finset.sort_nodup _ _), Finset.sort_toFinset]
  rfl

theorem dec_code (G : Finset ℕ) : dec (finiteSetCode G) = G := by
  apply srt_inj
  rw [srt_dec, code_eq, codeL_eq, Nat.bitIndices_sum_map_two_pow (srt_sortedLT G)]

theorem code_dec (c : ℕ) : finiteSetCode (dec c) = c := by
  rw [code_eq, codeL_eq, srt_dec, Nat.sum_map_two_pow_bitIndices]

theorem bitsL_eq_srt (c : ℕ) : bitsL c = srt (dec c) := by rw [bitsL_eq, srt_dec]

theorem mem_foldl_union (L : List (Finset ℕ)) (init : Finset ℕ) (x : ℕ) :
    x ∈ L.foldl (· ∪ ·) init ↔ x ∈ init ∨ ∃ F ∈ L, x ∈ F := by
  induction L generalizing init with
  | nil => simp
  | cons a L ih =>
    simp only [List.foldl_cons, ih, Finset.mem_union, List.mem_cons]
    constructor
    · rintro ((h | h) | ⟨F, hF, hx⟩)
      · exact Or.inl h
      · exact Or.inr ⟨a, Or.inl rfl, h⟩
      · exact Or.inr ⟨F, Or.inr hF, hx⟩
    · rintro (h | ⟨F, (rfl | hF), hx⟩)
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr hx)
      · exact Or.inr ⟨F, hF, hx⟩

theorem le_foldr_max (A : List ℕ) (x : ℕ) (h : x ∈ A) : x ≤ A.foldr max 0 := by
  induction A with
  | nil => simp at h
  | cons a A ih =>
    simp only [List.foldr_cons]
    rcases List.mem_cons.1 h with rfl | h
    · exact le_max_left _ _
    · exact le_trans (ih h) (le_max_right _ _)

def unionF (p : Machine) (t : ℕ) : Finset ℕ :=
  ((words t).map (fastPosition p t)).foldl (· ∪ ·) ∅

theorem unionL_eq (p : Machine) (t : ℕ) : unionL p t = srt (unionF p t) := by
  symm
  apply srt_eq_of (sortedLT_filter_range _ _)
  intro x
  simp only [unionL, unionF, List.mem_filter, List.mem_range, decide_eq_true_eq,
    mem_foldl_union, Finset.notMem_empty, false_or, List.mem_flatten, List.mem_map]
  constructor
  · rintro ⟨_, L, ⟨u, hu, rfl⟩, hx⟩
    exact ⟨_, ⟨u, hu, rfl⟩, by rw [← fast_eq] at hx; exact mem_srt.1 hx⟩
  · rintro ⟨_, ⟨u, hu, rfl⟩, hx⟩
    have hx' : x ∈ stg p [] u t := by rw [← fast_eq]; exact mem_srt.2 hx
    refine ⟨Nat.lt_succ_of_le (le_foldr_max _ _ ?_), _, ⟨u, hu, rfl⟩, hx'⟩
    exact List.mem_flatten.2 ⟨_, List.mem_map.2 ⟨u, hu, rfl⟩, hx'⟩

theorem candidates_eq (p : Machine) (t : ℕ) :
    candidates p t =
      (((unionF p t).powerset.image finiteSetCode).sort (· ≤ ·)).map dec := rfl

theorem candidatesS_eq (p : Machine) (t : ℕ) : candidatesS p t = (candidates p t).map srt := by
  rw [candidates_eq, List.map_map]
  have hfun : (srt ∘ dec) = bitsL := by funext c; exact (bitsL_eq_srt c).symm
  rw [hfun, candidatesS]
  congr 1
  symm
  apply (Finset.sortedLT_sort _).eq_of_mem_iff (sortedLT_filter_range _ _)
  intro c
  rw [Finset.mem_sort, Finset.mem_image, List.mem_filter, List.mem_range, unionL_eq,
    bitsL_eq_srt, subL_srt, decide_eq_true_eq, ← code_eq]
  constructor
  · rintro ⟨G, hG, rfl⟩
    rw [Finset.mem_powerset] at hG
    refine ⟨Nat.lt_succ_of_le (Finset.sum_le_sum_of_subset hG), ?_⟩
    rw [dec_code]; exact hG
  · rintro ⟨_, h⟩
    exact ⟨dec c, Finset.mem_powerset.2 h, code_dec c⟩

def collectOnceS (p : Machine) (k t : ℕ) (b : STab) : STab :=
  Option.casesOn (motive := fun _ => STab)
    ((candidatesS p t).find? (fun F => collectableS p k t F b)) b
    (fun F => b.map fun row =>
      (row.1, if eligibleS p t F row = true then (F, true, row.2.2.2.1, true) else row.2))

theorem collectOnceS_cvT (p : Machine) (k t : ℕ) (b : Table) :
    collectOnceS p k t (cvT b) = cvT (collectOnce p k t b) := by
  have hf : (candidatesS p t).find? (fun F => collectableS p k t F (cvT b)) =
      ((candidates p t).find? (fun F => collectable p k t F b)).map srt := by
    rw [candidatesS_eq, List.find?_map]
    congr 2
    funext F
    simp [collectableS_cvT]
  unfold collectOnceS collectOnce
  rw [hf]
  rcases h : (candidates p t).find? (fun F => collectable p k t F b) with _ | F
  · rfl
  · simp only [Option.map_some]
    unfold cvT
    rw [List.map_map, List.map_map]
    apply List.map_congr_left
    intro row _
    obtain ⟨u, G, fr, r1, r2⟩ := row
    have he := eligibleS_cv p t F (u, (G, fr, r1, r2))
    simp only [Function.comp_apply] at he ⊢
    rw [he]
    by_cases hel : eligible p t F (u, (G, fr, r1, r2)) = true
    · rw [if_pos hel, if_pos hel]; rfl
    · rw [if_neg hel, if_neg hel]

def collectLoopS (p : Machine) (k t n : ℕ) (b : STab) : STab := (collectOnceS p k t)^[n] b

theorem collectLoopS_cvT (p : Machine) (k t n : ℕ) (b : Table) :
    collectLoopS p k t n (cvT b) = cvT (collectLoop p k t n b) := by
  induction n generalizing b with
  | zero => rfl
  | succ n ih =>
    unfold collectLoopS at ih ⊢
    rw [Function.iterate_succ_apply, collectOnceS_cvT, ih]
    rfl

def historyS (m p : Machine) (k l t : ℕ) : STab :=
  Nat.rec (motive := fun _ => STab) [([], ([], false, false, false))]
    (fun t H => collectLoopS p k (t + 1) (2 ^ (k + 2)) (scatterS m p l (t + 1) H)) t

theorem historyS_cvT (m p : Machine) (k l t : ℕ) :
    historyS m p k l t = cvT (history m p k l t) := by
  induction t with
  | zero => simp [historyS, history, cvT, cv, srt_empty]
  | succ t ih =>
    show collectLoopS p k (t + 1) (2 ^ (k + 2)) (scatterS m p l (t + 1) (historyS m p k l t)) = _
    rw [ih, scatterS_cvT, collectLoopS_cvT]
    rfl

theorem encode_history (m p : Machine) (k l t : ℕ) :
    Encodable.encode (history m p k l t) = Encodable.encode (historyS m p k l t) := by
  rw [historyS_cvT, encode_cvT]

section PR
open Primrec

theorem words_primrec : Primrec words := by
  have hg : Primrec₂ (fun (_ : ℕ × List Word) (u : Word) => [u ++ [false], u ++ [true]]) :=
    list_cons.comp (list_append.comp snd (const [false]))
      (list_cons.comp (list_append.comp snd (const [true])) (const []))
  have hf : Primrec₂ (fun (_ : ℕ) (IH : List Word) =>
      IH.flatMap (fun u => [u ++ [false], u ++ [true]])) :=
    list_flatMap snd hg
  refine (nat_rec₁ [[]] hf).of_eq ?_
  intro n
  induction n with
  | zero => rfl
  | succ n ih => simp only [words] at ih ⊢; rw [← ih]

theorem memP : PrimrecRel (fun (a : List ℕ) (L : List (List ℕ)) => a ∈ L) := by
  have h := PrimrecRel.exists_mem_list (Primrec.eq (α := List ℕ))
  refine (h.comp snd fst).of_eq ?_
  intro x; simp

theorem memN : PrimrecRel (fun (a : ℕ) (L : List ℕ) => a ∈ L) := by
  have h := PrimrecRel.exists_mem_list (Primrec.eq (α := ℕ))
  refine (h.comp snd fst).of_eq ?_
  intro x; simp

theorem subL_primrec : Primrec₂ subL := by
  have h := PrimrecRel.forall_mem_list memN
  exact h.decide

variable (m p : Machine)

theorem stg_primrec (M : Machine) : Primrec (fun x : Word × Word × ℕ => stg M x.1 x.2.1 x.2.2) :=
  stage_primrec M

theorem catS_primrec : Primrec (fun x : ℕ × ℕ => catS m x.1 x.2) := by
  have hf : Primrec (fun x : ℕ × ℕ => (List.range (x.1 + 1)).flatMap words) :=
    list_flatMap (list_range.comp (succ.comp fst)) (words_primrec.comp snd)
  have hg : Primrec₂ (fun (x : ℕ × ℕ) (q : Word) => stg m q [] x.2) :=
    (stg_primrec m).comp (pair snd (pair (const []) (snd.comp fst)))
  exact list_map hf hg

theorem lookupS_primrec : Primrec₂ lookupS := by
  have hh : Primrec₂ (fun (x : Word × STab) (y : (Word × SS) × SS) =>
      if x.1 = y.1.1 then y.1.2 else y.2) :=
    Primrec.ite (Primrec.eq.comp (fst.comp fst) (fst.comp (fst.comp snd)))
      (snd.comp (fst.comp snd)) (snd.comp snd)
  exact (list_foldr snd (const (([], false, false, false) : SS)) hh).of_eq (fun x => rfl)

theorem scatterS_primrec : Primrec (fun x : ℕ × ℕ × STab => scatterS m p x.1 x.2.1 x.2.2) := by
  have hL : Primrec (fun y : (ℕ × ℕ × STab) × Word =>
      lookupS (y.2.take (y.1.2.1 - 1)) y.1.2.2) :=
    lookupS_primrec.comp (list_take.comp (nat_sub.comp (fst.comp (snd.comp fst)) (const 1)) snd)
      (snd.comp (snd.comp fst))
  have hcat : Primrec (fun y : (ℕ × ℕ × STab) × Word => catS m y.1.1 y.1.2.1) :=
    (catS_primrec m).comp (pair (fst.comp fst) (fst.comp (snd.comp fst)))
  have hc : PrimrecPred (fun y : (ℕ × ℕ × STab) × Word =>
      ((lookupS (y.2.take (y.1.2.1 - 1)) y.1.2.2).2.1 &&
        decide ((lookupS (y.2.take (y.1.2.1 - 1)) y.1.2.2).1 ∈ catS m y.1.1 y.1.2.1)) = true) :=
    Primrec.eq.comp (Primrec.and.comp (fst.comp (snd.comp hL))
      (memP.decide.comp (fst.comp hL) hcat)) (const true)
  have hA : Primrec (fun y : (ℕ × ℕ × STab) × Word =>
      ((stg p [] y.2 y.1.2.1, false, true, false) : SS)) :=
    pair ((stg_primrec p).comp (pair (const []) (pair snd (fst.comp (snd.comp fst)))))
      (const (false, true, false))
  have hB : Primrec (fun y : (ℕ × ℕ × STab) × Word =>
      (((lookupS (y.2.take (y.1.2.1 - 1)) y.1.2.2).1,
        (lookupS (y.2.take (y.1.2.1 - 1)) y.1.2.2).2.1, false, false) : SS)) :=
    pair (fst.comp hL) (pair (fst.comp (snd.comp hL)) (const (false, false)))
  have hg : Primrec₂ (fun (x : ℕ × ℕ × STab) (u : Word) =>
      (u, if (((lookupS (u.take (x.2.1 - 1)) x.2.2).2.1 &&
          decide ((lookupS (u.take (x.2.1 - 1)) x.2.2).1 ∈ catS m x.1 x.2.1)) = true)
        then ((stg p [] u x.2.1, false, true, false) : SS)
        else ((lookupS (u.take (x.2.1 - 1)) x.2.2).1,
          (lookupS (u.take (x.2.1 - 1)) x.2.2).2.1, false, false))) :=
    pair snd (Primrec.ite hc hA hB)
  exact (list_map (words_primrec.comp (fst.comp snd)) hg).of_eq (fun x => rfl)

theorem eligibleS_primrec :
    Primrec (fun x : ℕ × List ℕ × (Word × SS) => eligibleS p x.1 x.2.1 x.2.2) := by
  refine (Primrec.and.comp (Primrec.not.comp (fst.comp (snd.comp (snd.comp (snd.comp snd)))))
    (Primrec.and.comp (subL_primrec.comp (fst.comp (snd.comp (snd.comp snd))) (fst.comp snd))
      (subL_primrec.comp (fst.comp snd)
        ((stg_primrec p).comp (pair (const []) (pair (fst.comp (snd.comp snd)) fst)))))).of_eq ?_
  intro x; rfl

theorem batchCountS_primrec :
    Primrec (fun x : ℕ × List ℕ × STab => batchCountS p x.1 x.2.1 x.2.2) := by
  have hR : PrimrecRel (fun (r : Word × SS) (x : ℕ × List ℕ) => eligibleS p x.1 x.2 r = true) :=
    Primrec.eq.comp ((eligibleS_primrec p).comp (pair (fst.comp snd) (pair (snd.comp snd) fst)))
      (const true)
  have h := PrimrecRel.listFilter hR
  refine (list_length.comp (h.comp (snd.comp snd) (pair fst (fst.comp snd)))).of_eq ?_
  intro x
  simp [batchCountS]

theorem pow2_primrec : Primrec (fun n : ℕ => 2 ^ n) :=
  (Primrec₂.unpaired'.1 Nat.Primrec.pow).comp (const 2) Primrec.id

theorem collectableS_primrec :
    Primrec (fun x : ℕ × ℕ × List ℕ × STab => collectableS p x.1 x.2.1 x.2.2.1 x.2.2.2) := by
  refine (nat_le.decide.comp (pow2_primrec.comp (fst.comp snd))
    (nat_mul.comp (pow2_primrec.comp (nat_add.comp fst (const 2)))
      ((batchCountS_primrec p).comp (snd)))).of_eq ?_
  intro x; rfl

theorem bitsL_primrec : Primrec bitsL := by
  have hR : PrimrecRel (fun (i c : ℕ) => c.testBit i = true) := by
    refine (Primrec.eq.comp (nat_mod.comp (nat_div.comp snd (pow2_primrec.comp fst)) (const 2))
      (const 1)).of_eq ?_
    intro x; show _ ↔ x.2.testBit x.1 = true; rw [Nat.testBit_eq_decide_div_mod_eq]; simp
  have h := PrimrecRel.listFilter hR
  refine (h.comp (list_range.comp succ) Primrec.id).of_eq ?_
  intro c; simp [bitsL]

theorem codeL_primrec : Primrec codeL := by
  have hh : Primrec₂ (fun (_ : List ℕ) (y : ℕ × ℕ) => 2 ^ y.1 + y.2) :=
    nat_add.comp (pow2_primrec.comp (fst.comp snd)) (snd.comp snd)
  exact (list_foldr Primrec.id (const 0) hh).of_eq (fun L => rfl)

theorem unionL_primrec : Primrec (fun t => unionL p t) := by
  have hA : Primrec (fun t : ℕ => ((words t).map (fun u => stg p [] u t)).flatten) :=
    list_flatten.comp (list_map words_primrec
      ((stg_primrec p).comp (pair (const []) (pair snd fst))))
  have hM : Primrec (fun t : ℕ => ((words t).map (fun u => stg p [] u t)).flatten.foldr max 0) :=
    list_foldr hA (const 0)
      (show Primrec₂ (fun (_ : ℕ) (y : ℕ × ℕ) => max y.1 y.2) from nat_max.comp (fst.comp snd) (snd.comp snd))
  have hR : PrimrecRel (fun (x : ℕ) (L : List ℕ) => x ∈ L) := memN
  refine ((PrimrecRel.listFilter hR).comp (list_range.comp (succ.comp hM)) hA).of_eq ?_
  intro t; rfl

theorem candidatesS_primrec : Primrec (fun t => candidatesS p t) := by
  have hR : PrimrecRel (fun (c : ℕ) (U : List ℕ) => subL (bitsL c) U = true) :=
    Primrec.eq.comp (subL_primrec.comp (bitsL_primrec.comp fst) snd) (const true)
  have hU := unionL_primrec p
  refine (list_map ((PrimrecRel.listFilter hR).comp
    (list_range.comp (succ.comp (codeL_primrec.comp hU))) hU)
    (show Primrec₂ (fun (_ : ℕ) (c : ℕ) => bitsL c) from bitsL_primrec.comp snd)).of_eq ?_
  intro t; simp [candidatesS]

def findS (P : List ℕ → Bool) (L : List (List ℕ)) : Option (List ℕ) :=
  L.foldr (fun x acc => if P x = true then some x else acc) none

theorem findS_eq (P : List ℕ → Bool) (L : List (List ℕ)) : findS P L = L.find? P := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    simp only [findS, List.foldr_cons, List.find?_cons] at ih ⊢
    rw [ih]; cases P a <;> rfl

theorem collectOnceS_primrec :
    Primrec (fun x : ℕ × ℕ × STab => collectOnceS p x.1 x.2.1 x.2.2) := by
  have hh : Primrec₂ (fun (x : ℕ × ℕ × STab) (y : List ℕ × Option (List ℕ)) =>
      if collectableS p x.1 x.2.1 y.1 x.2.2 = true then some y.1 else y.2) :=
    Primrec.ite (Primrec.eq.comp ((collectableS_primrec p).comp
        (pair (fst.comp fst) (pair (fst.comp (snd.comp fst))
          (pair (fst.comp snd) (snd.comp (snd.comp fst)))))) (const true))
      (option_some.comp (fst.comp snd)) (snd.comp snd)
  have ho : Primrec (fun x : ℕ × ℕ × STab =>
      (candidatesS p x.2.1).find? (fun F => collectableS p x.1 x.2.1 F x.2.2)) := by
    refine (list_foldr ((candidatesS_primrec p).comp (fst.comp snd)) (const none) hh).of_eq ?_
    intro x
    rw [← findS_eq]; rfl
  have hrow : Primrec₂ (fun (a : (ℕ × ℕ × STab) × List ℕ) (row : Word × SS) =>
      (row.1, if eligibleS p a.1.2.1 a.2 row = true then
        ((a.2, true, row.2.2.2.1, true) : SS) else row.2)) :=
    pair (fst.comp snd) (Primrec.ite
      (Primrec.eq.comp ((eligibleS_primrec p).comp
        (pair (fst.comp (snd.comp (fst.comp fst))) (pair (snd.comp fst) snd))) (const true))
      (pair (snd.comp fst) (pair (const true)
        (pair (fst.comp (snd.comp (snd.comp (snd.comp snd)))) (const true))))
      (snd.comp snd))
  have hg : Primrec₂ (fun (x : ℕ × ℕ × STab) (F : List ℕ) =>
      x.2.2.map fun row => (row.1, if eligibleS p x.2.1 F row = true then
        ((F, true, row.2.2.2.1, true) : SS) else row.2)) :=
    list_map (snd.comp (snd.comp fst)) hrow
  exact (option_casesOn ho (snd.comp snd) hg).of_eq (fun x => rfl)

attribute [local irreducible] collectOnceS scatterS in
theorem collectLoopS_primrec :
    Primrec (fun x : ℕ × ℕ × ℕ × STab => collectLoopS p x.1 x.2.1 x.2.2.1 x.2.2.2) := by
  have hh : Primrec₂ (fun (x : ℕ × ℕ × ℕ × STab) (b : STab) => collectOnceS p x.1 x.2.1 b) :=
    Primrec.comp (f := fun y : ℕ × ℕ × STab => collectOnceS p y.1 y.2.1 y.2.2)
      (g := fun z : (ℕ × ℕ × ℕ × STab) × STab => (z.1.1, z.1.2.1, z.2))
      (collectOnceS_primrec p) (pair (fst.comp fst) (pair (fst.comp (snd.comp fst)) snd))
  exact (nat_iterate (fst.comp (snd.comp snd)) (snd.comp (snd.comp snd)) hh).of_eq (fun x => rfl)

attribute [local irreducible] collectOnceS scatterS collectLoopS in
theorem historyS_primrec :
    Primrec (fun z : ℕ × ℕ × ℕ => historyS m p z.1 z.2.1 z.2.2) := by
  have hg : Primrec₂ (fun (a : ℕ × ℕ) (y : ℕ × STab) =>
      collectLoopS p a.1 (y.1 + 1) (2 ^ (a.1 + 2)) (scatterS m p a.2 (y.1 + 1) y.2)) :=
    Primrec.comp (f := fun x : ℕ × ℕ × ℕ × STab => collectLoopS p x.1 x.2.1 x.2.2.1 x.2.2.2)
      (g := fun z : (ℕ × ℕ) × (ℕ × STab) =>
        (z.1.1, z.2.1 + 1, 2 ^ (z.1.1 + 2), scatterS m p z.1.2 (z.2.1 + 1) z.2.2))
      (collectLoopS_primrec p) (pair (fst.comp fst) (pair (succ.comp (fst.comp snd))
      (pair (pow2_primrec.comp (nat_add.comp (fst.comp fst) (const 2)))
        (Primrec.comp (f := fun x : ℕ × ℕ × STab => scatterS m p x.1 x.2.1 x.2.2)
          (g := fun z : (ℕ × ℕ) × (ℕ × STab) => (z.1.2, z.2.1 + 1, z.2.2))
          (scatterS_primrec m p) (pair (snd.comp fst)
          (pair (succ.comp (fst.comp snd)) (snd.comp snd)))))))
  have h := nat_rec (const ([([], ([], false, false, false))] : STab)) hg
  exact (h.comp (pair fst (fst.comp snd)) (snd.comp snd)).of_eq (fun z => rfl)

end PR

end EC224F

theorem solution (m p : Machine) :
    Computable (fun z : ℕ × ℕ × ℕ =>
      Encodable.encode (history m p z.1 z.2.1 z.2.2)) := by
  have h : (fun z : ℕ × ℕ × ℕ => Encodable.encode (history m p z.1 z.2.1 z.2.2)) =
      (fun z : ℕ × ℕ × ℕ => Encodable.encode (EC224F.historyS m p z.1 z.2.1 z.2.2)) := by
    funext z; exact EC224F.encode_history m p _ _ _
  rw [h]
  exact (Primrec.encode.comp (EC224F.historyS_primrec m p)).to_comp
