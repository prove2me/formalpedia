-- Prove2me | solution 1 for DynApproxIdx.Main.static_errata_descriptor_search
-- status  : ACCEPTED   (prove)
-- author  : @pcharalampo
-- created : 2026-12-18T10:50:01.90435+00:00
-- url     : https://prove2.me/submissions/845eceae-77ea-4277-bccb-110eeb54f69a

import Definitions.hex_4d.hex_0b.Def_DynApproxIdx_Main_StaticDescriptorSearch
import Theorems.hex_ea.hex_34.Thm_DynApproxIdx_Main_static_errata_descriptor_lce
set_option autoImplicit false
namespace DynApproxIdx.Main.StaticErrataOracleIndex.S2b
open ErrataDivergence

theorem lexLe_total : ∀ s t : Word, lexLe s t = true ∨ lexLe t s = true
  | [], t => by simp [lexLe]
  | a :: s, [] => by simp [lexLe]
  | a :: s, b :: t => by
    by_cases h1 : a < b
    · left; simp [lexLe, h1]
    · by_cases h2 : a = b
      · subst h2
        rcases lexLe_total s t with h | h
        · left; simpa [lexLe] using h
        · right; simpa [lexLe] using h
      · right
        have h3 : b < a := by omega
        simp [lexLe, h3]

theorem lexLe_trans : ∀ s t u : Word, lexLe s t = true → lexLe t u = true → lexLe s u = true
  | [], _, _, _, _ => by simp [lexLe]
  | a :: s, [], _, h, _ => by simp [lexLe] at h
  | a :: s, b :: t, [], _, h => by simp [lexLe] at h
  | a :: s, b :: t, c :: u, h1, h2 => by
    simp only [lexLe] at h1 h2 ⊢
    by_cases hab : a < b
    · by_cases hbc : b < c
      · have : a < c := by omega
        simp [this]
      · by_cases hbc' : b = c
        · subst hbc'
          simp [hab]
        · simp [hbc, hbc'] at h2
    · by_cases hab' : a = b
      · subst hab'
        by_cases hbc : a < c
        · simp [hbc]
        · by_cases hbc' : a = c
          · subst hbc'
            simp at h1 h2 ⊢
            exact lexLe_trans s t u h1 h2
          · simp [hbc, hbc'] at h2
      · simp [hab, hab'] at h1

theorem lexLe_iff_lcp : ∀ s t : Word, lexLe s t = true ↔
    (lcp s t = s.length ∨ ∃ a b, (s.drop (lcp s t)).head? = some a ∧
      (t.drop (lcp s t)).head? = some b ∧ a < b)
  | [], t => by simp [lexLe, lcp]
  | a :: s, [] => by simp [lexLe, lcp]
  | a :: s, b :: t => by
    by_cases hab : a = b
    · subst hab
      have e : lcp (a :: s) (a :: t) = lcp s t + 1 := by
        rw [lcp, if_pos rfl]; omega
      rw [e]
      simpa [lexLe] using lexLe_iff_lcp s t
    · have e : lcp (a :: s) (b :: t) = 0 := by simp [lcp, hab]
      rw [e]
      by_cases hlt : a < b
      · constructor
        · intro _
          exact Or.inr ⟨a, b, rfl, rfl, hlt⟩
        · intro _
          simp [lexLe, hlt]
      · have hba : b < a := by omega
        constructor
        · intro h
          simp [lexLe, hlt, hab] at h
        · intro h
          rcases h with h | ⟨x, y, hx, hy, hxy⟩
          · simp at h
          · simp at hx hy
            omega

end DynApproxIdx.Main.StaticErrataOracleIndex.S2b

namespace DynApproxIdx.Main.StaticErrataOracleIndex.S2b
open ErrataBuckets ErrataDivergence GreedyPrefix PairedStaticRectangles StaticRank
open DynApproxIdx.Main.StaticErrataOracleIndex.S2

theorem cls_le_two (p s : Word) : cls p s ≤ 2 := by
  unfold cls
  split_ifs <;> omega

theorem cls_nil (s : Word) : cls [] s = 1 := by simp [cls, isPre]

theorem cls_cons_nil (a : ℕ) (p : Word) : cls (a :: p) [] = 0 := by simp [cls, isPre, lexLe]

theorem cls_cons_cons_lt {a b : ℕ} (h : b < a) (p s : Word) : cls (a :: p) (b :: s) = 0 := by
  have hne : a ≠ b := by omega
  simp [cls, isPre, lexLe, h, hne]

theorem cls_cons_cons_gt {a b : ℕ} (h : a < b) (p s : Word) : cls (a :: p) (b :: s) = 2 := by
  have hne : a ≠ b := by omega
  have hn : ¬ b < a := by omega
  have hne' : ¬ b = a := by omega
  simp [cls, isPre, lexLe, hne, hn, hne']

theorem cls_cons_cons_eq (a : ℕ) (p s : Word) : cls (a :: p) (a :: s) = cls p s := by
  simp [cls, isPre, lexLe]

theorem cls_mono : ∀ (p s t : Word), lexLe s t = true → cls p s ≤ cls p t
  | [], s, t, _ => by simp [cls_nil]
  | a :: p, [], t, _ => by simp [cls_cons_nil]
  | a :: p, b :: s, [], h => by simp [lexLe] at h
  | a :: p, b :: s, c :: t, h => by
    simp only [lexLe] at h
    by_cases hbc : b < c
    · rcases lt_trichotomy b a with hba | hba | hba
      · have e1 := cls_cons_cons_lt hba p s
        omega
      · have e2 : cls (a :: p) (c :: t) = 2 := cls_cons_cons_gt (by omega) p t
        have e3 := cls_le_two (a :: p) (b :: s)
        omega
      · have e1 := cls_cons_cons_gt hba p s
        have e2 : cls (a :: p) (c :: t) = 2 := cls_cons_cons_gt (by omega) p t
        omega
    · by_cases hbc' : b = c
      · have h' : lexLe s t = true := by
          subst hbc'
          simpa [hbc] using h
        rcases lt_trichotomy b a with hba | hba | hba
        · have e1 := cls_cons_cons_lt hba p s
          have e2 : cls (a :: p) (c :: t) = 0 := cls_cons_cons_lt (by omega) p t
          omega
        · have e1 : cls (a :: p) (b :: s) = cls p s := by
            rw [← hba]; exact cls_cons_cons_eq b p s
          have e2 : cls (a :: p) (c :: t) = cls p t := by
            rw [← hba, ← hbc']; exact cls_cons_cons_eq b p t
          have := cls_mono p s t h'
          omega
        · have e1 := cls_cons_cons_gt hba p s
          have e2 : cls (a :: p) (c :: t) = 2 := cls_cons_cons_gt (by omega) p t
          omega
      · simp [hbc, hbc'] at h

theorem cls_eq_one_iff (p s : Word) : cls p s = 1 ↔ isPre p s = true := by
  unfold cls
  split_ifs with h1 h2 <;> simp_all

theorem split3 (f : Entry → ℕ) (hf : ∀ x, f x ≤ 2) :
    ∀ L : List Entry, L.Pairwise (fun x y => f x ≤ f y) →
      L = fBlk f 0 L ++ fBlk f 1 L ++ fBlk f 2 L
  | [], _ => rfl
  | x :: L, h => by
    have hp := List.pairwise_cons.mp h
    have ih := split3 f hf L hp.2
    have h2 := hf x
    unfold fBlk at ih ⊢
    by_cases h0 : f x = 0
    · have e0 : (x :: L).filter (fun e => decide (f e = 0)) =
          x :: L.filter (fun e => decide (f e = 0)) :=
        List.filter_cons_of_pos (by simp [h0])
      have e1 : (x :: L).filter (fun e => decide (f e = 1)) =
          L.filter (fun e => decide (f e = 1)) :=
        List.filter_cons_of_neg (by simp [h0])
      have e2 : (x :: L).filter (fun e => decide (f e = 2)) =
          L.filter (fun e => decide (f e = 2)) :=
        List.filter_cons_of_neg (by simp [h0])
      rw [e0, e1, e2, List.cons_append, List.cons_append]
      exact congrArg (x :: ·) ih
    · by_cases h1 : f x = 1
      · have hnil : L.filter (fun e => decide (f e = 0)) = [] := by
          apply List.filter_eq_nil_iff.mpr
          intro y hy
          have := hp.1 y hy
          simp only [decide_eq_true_eq]
          omega
        have e0 : (x :: L).filter (fun e => decide (f e = 0)) =
            L.filter (fun e => decide (f e = 0)) :=
          List.filter_cons_of_neg (by simp [h0])
        have e1 : (x :: L).filter (fun e => decide (f e = 1)) =
            x :: L.filter (fun e => decide (f e = 1)) :=
          List.filter_cons_of_pos (by simp [h1])
        have e2 : (x :: L).filter (fun e => decide (f e = 2)) =
            L.filter (fun e => decide (f e = 2)) :=
          List.filter_cons_of_neg (by simp [h1])
        rw [e0, e1, e2, hnil]
        rw [hnil] at ih
        simp only [List.nil_append, List.cons_append] at ih ⊢
        exact congrArg (x :: ·) ih
      · have h2' : f x = 2 := by omega
        have hnil0 : L.filter (fun e => decide (f e = 0)) = [] := by
          apply List.filter_eq_nil_iff.mpr
          intro y hy
          have := hp.1 y hy
          have := hf y
          simp only [decide_eq_true_eq]
          omega
        have hnil1 : L.filter (fun e => decide (f e = 1)) = [] := by
          apply List.filter_eq_nil_iff.mpr
          intro y hy
          have := hp.1 y hy
          have := hf y
          simp only [decide_eq_true_eq]
          omega
        have e0 : (x :: L).filter (fun e => decide (f e = 0)) =
            L.filter (fun e => decide (f e = 0)) :=
          List.filter_cons_of_neg (by simp [h0])
        have e1 : (x :: L).filter (fun e => decide (f e = 1)) =
            L.filter (fun e => decide (f e = 1)) :=
          List.filter_cons_of_neg (by simp [h1])
        have e2 : (x :: L).filter (fun e => decide (f e = 2)) =
            x :: L.filter (fun e => decide (f e = 2)) :=
          List.filter_cons_of_pos (by simp [h2'])
        rw [e0, e1, e2, hnil0, hnil1]
        rw [hnil0, hnil1] at ih
        simp only [List.nil_append] at ih ⊢
        exact congrArg (x :: ·) ih

theorem split3_cls (p : Word) (L : List Entry)
    (h : L.Pairwise (fun x y => cls p x.2 ≤ cls p y.2)) :
    L = clsBlk p 0 L ++ clsBlk p 1 L ++ clsBlk p 2 L :=
  split3 (fun e => cls p e.2) (fun e => cls_le_two p e.2) L h

theorem sortRows_pairwise (xs : List Entry) :
    (sortRows xs).Pairwise (fun a b => lexLe a.2 b.2 = true) :=
  List.pairwise_mergeSort (le := fun a b : Entry => lexLe a.2 b.2)
    (fun a b c h1 h2 => lexLe_trans _ _ _ h1 h2)
    (fun a b => Bool.or_eq_true_iff.mpr (lexLe_total a.2 b.2))
    xs

end DynApproxIdx.Main.StaticErrataOracleIndex.S2b
namespace DynApproxIdx.Main.DescLCE
open DynApproxIdx.Main.ErrataCosts DynApproxIdx.Main.ErrataDivergence
open DynApproxIdx.Main.StaticErrataOracleIndex.S2b (lexLe lexLe_iff_lcp)

theorem ad_word_length (src : ℕ → List ℕ) (D : Desc) (hD : D.Valid src) :
    (D.word src).length = D.total := by
  induction D with
  | nil => rfl
  | cons s D ih =>
    have hs : s.Valid src := hD s (by simp)
    have ht : Desc.Valid src D := fun t h => hD t (List.mem_cons_of_mem _ h)
    have hl : (s.word src).length = s.n := by
      cases s with
      | lit => rfl
      | span h o l =>
        simp only [Seg.Valid] at hs
        simp only [Seg.word, Seg.n, List.length_take, List.length_drop]
        omega
    specialize ih ht
    simp only [Desc.word, Desc.total, List.flatMap_cons, List.length_append, List.map_cons,
      List.sum_cons] at ih ⊢
    rw [hl, ih]

theorem ad_lceD (src : ℕ → List ℕ) (D E : Desc) (hD : D.Valid src) (hE : E.Valid src) :
    lceD src D E = lcp (D.word src) (E.word src) := static_errata_descriptor_lce.1 src D E hD hE

theorem ad_descAt (src : ℕ → List ℕ) (D : Desc) (hD : D.Valid src) (i : ℕ) :
    (descAt src D i).1 = (D.word src)[i]? := static_errata_descriptor_lce.2.2.1 src D i hD

theorem ad_lcp_comm (u v : Word) : lcp u v = lcp v u := by
  induction u generalizing v with
  | nil => cases v <;> simp [lcp]
  | cons a u ih =>
    cases v with
    | nil => simp [lcp]
    | cons b v =>
      rw [lcp, lcp, ih v]
      by_cases h : a = b
      · simp [h]
      · simp [h, Ne.symm h]

theorem ad_walk_probes (src : ℕ → List ℕ) (D E : Desc) :
    (walkC src D E).cost.lce + (walkC src D E).cost.letter ≤ (walkC src D E).cost.iter := (static_errata_descriptor_lce.2.1 src D E).2.2.2

theorem ad_walk_iter (src : ℕ → List ℕ) (D E : Desc) :
    (walkC src D E).cost.iter ≤ D.length + E.length := (static_errata_descriptor_lce.2.1 src D E).1

theorem ad_walk_outer (src : ℕ → List ℕ) (D E : Desc) :
    (walkC src D E).cost.outer ≤ D.length := (static_errata_descriptor_lce.2.1 src D E).2.1

theorem ad_walk_len (src : ℕ → List ℕ) (D E : Desc) :
    (walkC src D E).cost.len = 0 := (static_errata_descriptor_lce.2.1 src D E).2.2.1

theorem ad_descAt_cost (src : ℕ → List ℕ) (D : Desc) (i : ℕ) :
    (descAt src D i).2.letter ≤ 1 ∧ (descAt src D i).2.lce = 0 ∧ (descAt src D i).2.len = 0 ∧
      (descAt src D i).2.outer = 0 ∧ (descAt src D i).2.iter ≤ D.length := static_errata_descriptor_lce.2.2.2.1 src D i

theorem CostLe.add {C₁ C₂ : Cost} {a b c a' b' c' : ℕ} (h₁ : CostLe C₁ a b c)
    (h₂ : CostLe C₂ a' b' c') : CostLe (Cost.add C₁ C₂) (a + a') (b + b') (c + c') := by
  obtain ⟨h1, h2, h3, h4⟩ := h₁
  obtain ⟨h1', h2', h3', h4'⟩ := h₂
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [Cost.add] <;> omega

theorem CostLe.mono {C : Cost} {a b c a' b' c' : ℕ} (h : CostLe C a b c)
    (ha : a ≤ a') (hb : b ≤ b') (hc : c ≤ c') : CostLe C a' b' c' := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  exact ⟨h1, by omega, by omega, by omega⟩

theorem CostLe.zero : CostLe Cost.zero 0 0 0 := by
  simp [CostLe, Cost.zero]

theorem walk_CostLe (src : ℕ → List ℕ) (D E : Desc) :
    CostLe (walkC src D E).cost (D.length + E.length) (D.length + E.length) D.length := by
  have h1 := ad_walk_probes src D E
  have h2 := ad_walk_iter src D E
  have h3 := ad_walk_outer src D E
  have h4 := ad_walk_len src D E
  exact ⟨h4, by omega, h2, h3⟩

theorem descAt_CostLe (src : ℕ → List ℕ) (D : Desc) (i : ℕ) :
    CostLe (descAt src D i).2 1 D.length 0 := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := ad_descAt_cost src D i
  exact ⟨h3, by omega, h5, by omega⟩

theorem isPreW_iff_lcp : ∀ p s : Word, isPreW p s = true ↔ lcp p s = p.length
  | [], s => by simp [isPreW, lcp]
  | a :: p, [] => by
    have e : lcp (a :: p) [] = 0 := by simp [lcp]
    constructor
    · intro h; simp [isPreW] at h
    · intro h
      rw [e, List.length_cons] at h
      omega
  | a :: p, b :: s => by
    by_cases hab : a = b
    · subst hab
      have e : lcp (a :: p) (a :: s) = lcp p s + 1 := by
        rw [lcp, if_pos rfl]; omega
      have e2 : isPreW (a :: p) (a :: s) = isPreW p s := by simp [isPreW]
      rw [e, e2, isPreW_iff_lcp p s, List.length_cons]
      constructor <;> intro h <;> omega
    · have e : lcp (a :: p) (b :: s) = 0 := by simp [lcp, hab]
      have e2 : isPreW (a :: p) (b :: s) = false := by simp [isPreW, hab]
      rw [e, e2]
      constructor
      · intro h; simp at h
      · intro h
        rw [List.length_cons] at h
        omega

theorem lexLetters_iff (x y : Option ℕ) (c n : ℕ) (hne : c ≠ n) :
    lexLetters x y = true ↔ (c = n ∨ ∃ a b, x = some a ∧ y = some b ∧ a < b) := by
  cases x with
  | none =>
    constructor
    · intro h; simp [lexLetters] at h
    · rintro (h | ⟨a, b, ha, _, _⟩)
      · exact absurd h hne
      · simp at ha
  | some a =>
    cases y with
    | none =>
      constructor
      · intro h; simp [lexLetters] at h
      · rintro (h | ⟨a', b, _, hb, _⟩)
        · exact absurd h hne
        · simp at hb
    | some b =>
      constructor
      · intro h
        right
        exact ⟨a, b, rfl, rfl, by simpa [lexLetters] using h⟩
      · rintro (h | ⟨a', b', ha, hb, hab⟩)
        · exact absurd h hne
        · have h1 : a = a' := by simpa using ha
          have h2 : b = b' := by simpa using hb
          subst h1
          subst h2
          simp [lexLetters, hab]

theorem lexTail_val (src : ℕ → List ℕ) (D E : Desc) (hD : D.Valid src) (hE : E.Valid src)
    (c : ℕ) (hc : c = lcp (D.word src) (E.word src)) :
    (lexTail src D E c).1 = lexLe (D.word src) (E.word src) := by
  have hl : (D.word src).length = D.total := ad_word_length src D hD
  have key := lexLe_iff_lcp (D.word src) (E.word src)
  rw [← hc] at key
  by_cases h : c = D.total
  · have h1 : lexLe (D.word src) (E.word src) = true := key.mpr (Or.inl (by omega))
    simp [lexTail, h, h1]
  · have hne : c ≠ (D.word src).length := by omega
    unfold lexTail
    rw [if_neg h]
    show lexLetters (descAt src D c).1 (descAt src E c).1 = lexLe (D.word src) (E.word src)
    rw [ad_descAt src D hD c, ad_descAt src E hE c]
    rw [Bool.eq_iff_iff, lexLetters_iff _ _ c (D.word src).length hne, key]
    simp [List.head?_drop]

theorem lexLeC_val (src : ℕ → List ℕ) (D E : Desc) (hD : D.Valid src) (hE : E.Valid src) :
    (lexLeC src D E).1 = lexLe (D.word src) (E.word src) :=
  lexTail_val src D E hD hE _ (ad_lceD src D E hD hE)

theorem lexLeD_eq (src : ℕ → List ℕ) (D E : Desc) (hD : D.Valid src) (hE : E.Valid src) :
    lexLeD src D E = lexLe (D.word src) (E.word src) :=
  lexLeC_val src D E hD hE

theorem lexTail_CostLe (src : ℕ → List ℕ) (D E : Desc) (c : ℕ) :
    CostLe (lexTail src D E c).2 2 (D.length + E.length) 0 := by
  by_cases h : c = D.total
  · have : (lexTail src D E c).2 = Cost.zero := by simp [lexTail, h]
    rw [this]
    exact CostLe.mono CostLe.zero (by omega) (by omega) (by omega)
  · have e : (lexTail src D E c).2 = Cost.add (descAt src D c).2 (descAt src E c).2 := by
      simp [lexTail, h]
    rw [e]
    have h1 := descAt_CostLe src D c
    have h2 := descAt_CostLe src E c
    exact CostLe.mono (CostLe.add h1 h2) (by omega) (by omega) (by omega)

theorem lexLeC_CostLe (src : ℕ → List ℕ) (D E : Desc) :
    CostLe (lexLeC src D E).2 (D.length + E.length + 2) (2 * (D.length + E.length)) D.length := by
  have h := CostLe.add (walk_CostLe src D E) (lexTail_CostLe src D E (walkC src D E).val)
  exact CostLe.mono h (by omega) (by omega) (by omega)

theorem isPreC_val (src : ℕ → List ℕ) (p s : Desc) (hp : p.Valid src) (hs : s.Valid src) :
    (isPreC src p s).1 = isPreW (p.word src) (s.word src) := by
  have hc : (walkC src p s).val = lcp (p.word src) (s.word src) := ad_lceD src p s hp hs
  have hl : (p.word src).length = p.total := ad_word_length src p hp
  show decide ((walkC src p s).val = p.total) = isPreW (p.word src) (s.word src)
  rw [Bool.eq_iff_iff, decide_eq_true_eq, isPreW_iff_lcp, hc, hl]

theorem isPreC_CostLe (src : ℕ → List ℕ) (p s : Desc) :
    CostLe (isPreC src p s).2 (p.length + s.length) (p.length + s.length) p.length :=
  walk_CostLe src p s

theorem clsTail_val (src : ℕ → List ℕ) (p s : Desc) (hp : p.Valid src) (hs : s.Valid src)
    (c : ℕ) (hc : c = lcp (p.word src) (s.word src)) :
    (clsTail src p s c).1 = clsW (p.word src) (s.word src) := by
  have hl : (p.word src).length = p.total := ad_word_length src p hp
  have hnP : isPreW (p.word src) (s.word src) = true ↔ c = p.total := by
    rw [isPreW_iff_lcp, ← hc, hl]
  have hL : (lexTail src s p c).1 = lexLe (s.word src) (p.word src) :=
    lexTail_val src s p hs hp c (by rw [hc]; exact ad_lcp_comm _ _)
  by_cases h : c = p.total
  · have h2 : isPreW (p.word src) (s.word src) = true := hnP.mpr h
    simp [clsTail, clsW, h, h2]
  · have h2 : ¬ isPreW (p.word src) (s.word src) = true := fun h' => h (hnP.mp h')
    by_cases hx : lexLe (s.word src) (p.word src) = true
    · simp [clsTail, clsW, h, h2, hL, hx]
    · simp [clsTail, clsW, h, h2, hL, hx]

theorem clsC_val (src : ℕ → List ℕ) (p s : Desc) (hp : p.Valid src) (hs : s.Valid src) :
    (clsC src p s).1 = clsW (p.word src) (s.word src) :=
  clsTail_val src p s hp hs _ (ad_lceD src p s hp hs)

theorem clsD_eq (src : ℕ → List ℕ) (p s : Desc) (hp : p.Valid src) (hs : s.Valid src) :
    clsD src p s = clsW (p.word src) (s.word src) :=
  clsC_val src p s hp hs

theorem clsD_congr_word (src : ℕ → List ℕ) (p s s' : Desc) (hp : p.Valid src)
    (hs : s.Valid src) (hs' : s'.Valid src) (h : s.word src = s'.word src) :
    clsD src p s = clsD src p s' := by
  rw [clsD_eq src p s hp hs, clsD_eq src p s' hp hs', h]

theorem clsTail_CostLe (src : ℕ → List ℕ) (p s : Desc) (c : ℕ) :
    CostLe (clsTail src p s c).2 2 (s.length + p.length) 0 := by
  have hl := lexTail_CostLe src s p c
  by_cases h : c = p.total
  · have : (clsTail src p s c).2 = Cost.zero := by simp [clsTail, h]
    rw [this]
    exact CostLe.mono CostLe.zero (by omega) (by omega) (by omega)
  · by_cases hb : (lexTail src s p c).1 = true
    · have : (clsTail src p s c).2 = (lexTail src s p c).2 := by simp [clsTail, h, hb]
      rw [this]; exact hl
    · have : (clsTail src p s c).2 = (lexTail src s p c).2 := by simp [clsTail, h, hb]
      rw [this]; exact hl

theorem clsC_CostLe (src : ℕ → List ℕ) (p s : Desc) :
    CostLe (clsC src p s).2 (p.length + s.length + 2) (2 * (p.length + s.length)) p.length := by
  have h := CostLe.add (walk_CostLe src p s) (clsTail_CostLe src p s (walkC src p s).val)
  exact CostLe.mono h (by omega) (by omega) (by omega)

theorem bsearchC_nil (P : ℕ → Bool) (lo hi : ℕ) (h : ¬ lo < hi) :
    bsearchC P lo hi = (lo, 0) := by
  rw [bsearchC, dif_neg h]

theorem bsearchC_true (P : ℕ → Bool) (lo hi : ℕ) (h : lo < hi)
    (hp : P (lo + (hi - lo) / 2) = true) :
    bsearchC P lo hi = ((bsearchC P (lo + (hi - lo) / 2 + 1) hi).1,
      (bsearchC P (lo + (hi - lo) / 2 + 1) hi).2 + 1) := by
  rw [bsearchC, dif_pos h, if_pos hp]

theorem bsearchC_false (P : ℕ → Bool) (lo hi : ℕ) (h : lo < hi)
    (hp : P (lo + (hi - lo) / 2) = false) :
    bsearchC P lo hi = ((bsearchC P lo (lo + (hi - lo) / 2)).1,
      (bsearchC P lo (lo + (hi - lo) / 2)).2 + 1) := by
  have hn : ¬ (P (lo + (hi - lo) / 2) = true) := by simp [hp]
  rw [bsearchC, dif_pos h, if_neg hn]

theorem bsearchC_true_fst (P : ℕ → Bool) (lo hi : ℕ) (h : lo < hi)
    (hp : P (lo + (hi - lo) / 2) = true) :
    (bsearchC P lo hi).1 = (bsearchC P (lo + (hi - lo) / 2 + 1) hi).1 :=
  by rw [bsearchC_true P lo hi h hp]

theorem bsearchC_true_snd (P : ℕ → Bool) (lo hi : ℕ) (h : lo < hi)
    (hp : P (lo + (hi - lo) / 2) = true) :
    (bsearchC P lo hi).2 = (bsearchC P (lo + (hi - lo) / 2 + 1) hi).2 + 1 :=
  congrArg Prod.snd (bsearchC_true P lo hi h hp)

theorem bsearchC_false_fst (P : ℕ → Bool) (lo hi : ℕ) (h : lo < hi)
    (hp : P (lo + (hi - lo) / 2) = false) :
    (bsearchC P lo hi).1 = (bsearchC P lo (lo + (hi - lo) / 2)).1 :=
  by rw [bsearchC_false P lo hi h hp]

theorem bsearchC_false_snd (P : ℕ → Bool) (lo hi : ℕ) (h : lo < hi)
    (hp : P (lo + (hi - lo) / 2) = false) :
    (bsearchC P lo hi).2 = (bsearchC P lo (lo + (hi - lo) / 2)).2 + 1 :=
  congrArg Prod.snd (bsearchC_false P lo hi h hp)

theorem bsearchC_spec (P : ℕ → Bool) :
    ∀ (d lo hi : ℕ), hi - lo = d → lo ≤ hi →
      (∀ i j, lo ≤ i → i ≤ j → j < hi → P j = true → P i = true) →
      lo ≤ (bsearchC P lo hi).1 ∧ (bsearchC P lo hi).1 ≤ hi ∧
      (∀ j, lo ≤ j → j < (bsearchC P lo hi).1 → P j = true) ∧
      ((bsearchC P lo hi).1 < hi → P (bsearchC P lo hi).1 = false) := by
  intro d
  refine Nat.strong_induction_on d ?_
  intro d ih lo hi hd hle hmono
  by_cases h : lo < hi
  · have hm1 : lo ≤ lo + (hi - lo) / 2 := by omega
    have hm2 : lo + (hi - lo) / 2 < hi := by omega
    by_cases hp : P (lo + (hi - lo) / 2) = true
    · obtain ⟨a1, a2, a3, a4⟩ := ih (hi - (lo + (hi - lo) / 2 + 1)) (by omega)
        (lo + (hi - lo) / 2 + 1) hi rfl (by omega)
        (fun i j hi' hij hj => hmono i j (by omega) hij hj)
      rw [bsearchC_true_fst P lo hi h hp]
      refine ⟨by omega, a2, ?_, a4⟩
      intro j hj1 hj2
      by_cases hjm : j < lo + (hi - lo) / 2 + 1
      · exact hmono j (lo + (hi - lo) / 2) hj1 (by omega) hm2 hp
      · exact a3 j (by omega) hj2
    · have hpf : P (lo + (hi - lo) / 2) = false := by simpa using hp
      obtain ⟨a1, a2, a3, a4⟩ := ih (lo + (hi - lo) / 2 - lo) (by omega)
        lo (lo + (hi - lo) / 2) rfl hm1
        (fun i j hi' hij hj => hmono i j hi' hij (by omega))
      rw [bsearchC_false_fst P lo hi h hpf]
      refine ⟨a1, by omega, a3, ?_⟩
      intro hr
      by_cases hrm : (bsearchC P lo (lo + (hi - lo) / 2)).1 < lo + (hi - lo) / 2
      · exact a4 hrm
      · have e : (bsearchC P lo (lo + (hi - lo) / 2)).1 = lo + (hi - lo) / 2 := by omega
        rw [e]
        exact hpf
  · have hlo : lo = hi := by omega
    rw [bsearchC_nil P lo hi h]
    refine ⟨Nat.le_refl _, hle, ?_, ?_⟩
    · intro j hj1 hj2
      exact absurd hj2 (show ¬ j < lo by omega)
    · intro hr
      exact absurd hr h

theorem bsearchC_count (P : ℕ → Bool) : ∀ (c lo hi : ℕ), hi - lo < 2 ^ c →
    (bsearchC P lo hi).2 ≤ c := by
  intro c
  induction c with
  | zero =>
    intro lo hi h
    have h1 : (2 : ℕ) ^ 0 = 1 := by norm_num
    have hlt : ¬ lo < hi := by omega
    simp [bsearchC_nil P lo hi hlt]
  | succ c ih =>
    intro lo hi h
    have h2 : (2 : ℕ) ^ (c + 1) = 2 * 2 ^ c := by ring
    by_cases hlt : lo < hi
    · have hm1 : lo ≤ lo + (hi - lo) / 2 := by omega
      by_cases hp : P (lo + (hi - lo) / 2) = true
      · rw [bsearchC_true_snd P lo hi hlt hp]
        have := ih (lo + (hi - lo) / 2 + 1) hi (by omega)
        omega
      · have hpf : P (lo + (hi - lo) / 2) = false := by simpa using hp
        rw [bsearchC_false_snd P lo hi hlt hpf]
        have := ih lo (lo + (hi - lo) / 2) (by omega)
        omega
    · simp [bsearchC_nil P lo hi hlt]

theorem bsearchC_count_log (P : ℕ → Bool) (lo hi : ℕ) :
    (bsearchC P lo hi).2 ≤ Nat.log 2 (hi - lo) + 1 :=
  bsearchC_count P (Nat.log 2 (hi - lo) + 1) lo hi (Nat.lt_pow_succ_log_self (by norm_num) _)

theorem bsearchK_nil (P : ℕ → Bool × Cost) (lo hi : ℕ) (h : ¬ lo < hi) :
    bsearchK P lo hi = (lo, Cost.zero) := by
  rw [bsearchK, dif_neg h]

theorem bsearchK_true (P : ℕ → Bool × Cost) (lo hi : ℕ) (h : lo < hi)
    (hp : (P (lo + (hi - lo) / 2)).1 = true) :
    bsearchK P lo hi = ((bsearchK P (lo + (hi - lo) / 2 + 1) hi).1,
      Cost.add (P (lo + (hi - lo) / 2)).2 (bsearchK P (lo + (hi - lo) / 2 + 1) hi).2) := by
  rw [bsearchK, dif_pos h, if_pos hp]

theorem bsearchK_false (P : ℕ → Bool × Cost) (lo hi : ℕ) (h : lo < hi)
    (hp : (P (lo + (hi - lo) / 2)).1 = false) :
    bsearchK P lo hi = ((bsearchK P lo (lo + (hi - lo) / 2)).1,
      Cost.add (P (lo + (hi - lo) / 2)).2 (bsearchK P lo (lo + (hi - lo) / 2)).2) := by
  have hn : ¬ ((P (lo + (hi - lo) / 2)).1 = true) := by simp [hp]
  rw [bsearchK, dif_pos h, if_neg hn]

theorem bsearchK_true_fst (P : ℕ → Bool × Cost) (lo hi : ℕ) (h : lo < hi)
    (hp : (P (lo + (hi - lo) / 2)).1 = true) :
    (bsearchK P lo hi).1 = (bsearchK P (lo + (hi - lo) / 2 + 1) hi).1 :=
  by rw [bsearchK_true P lo hi h hp]

theorem bsearchK_true_snd (P : ℕ → Bool × Cost) (lo hi : ℕ) (h : lo < hi)
    (hp : (P (lo + (hi - lo) / 2)).1 = true) :
    (bsearchK P lo hi).2 =
      Cost.add (P (lo + (hi - lo) / 2)).2 (bsearchK P (lo + (hi - lo) / 2 + 1) hi).2 :=
  congrArg Prod.snd (bsearchK_true P lo hi h hp)

theorem bsearchK_false_fst (P : ℕ → Bool × Cost) (lo hi : ℕ) (h : lo < hi)
    (hp : (P (lo + (hi - lo) / 2)).1 = false) :
    (bsearchK P lo hi).1 = (bsearchK P lo (lo + (hi - lo) / 2)).1 :=
  by rw [bsearchK_false P lo hi h hp]

theorem bsearchK_false_snd (P : ℕ → Bool × Cost) (lo hi : ℕ) (h : lo < hi)
    (hp : (P (lo + (hi - lo) / 2)).1 = false) :
    (bsearchK P lo hi).2 =
      Cost.add (P (lo + (hi - lo) / 2)).2 (bsearchK P lo (lo + (hi - lo) / 2)).2 :=
  congrArg Prod.snd (bsearchK_false P lo hi h hp)

theorem bsearchK_link (P : ℕ → Bool × Cost) (f : Cost → ℕ)
    (hadd : ∀ x y, f (Cost.add x y) = f x + f y) (hz : f Cost.zero = 0) (b : ℕ)
    (hb : ∀ i, f (P i).2 ≤ b) :
    ∀ (d lo hi : ℕ), hi - lo = d →
      (bsearchK P lo hi).1 = (bsearchC (fun i => (P i).1) lo hi).1 ∧
      f (bsearchK P lo hi).2 ≤ (bsearchC (fun i => (P i).1) lo hi).2 * b := by
  intro d
  refine Nat.strong_induction_on d ?_
  intro d ih lo hi hd
  by_cases h : lo < hi
  · by_cases hp : (P (lo + (hi - lo) / 2)).1 = true
    · obtain ⟨i1, i2⟩ := ih (hi - (lo + (hi - lo) / 2 + 1)) (by omega)
        (lo + (hi - lo) / 2 + 1) hi rfl
      rw [bsearchK_true_fst P lo hi h hp, bsearchK_true_snd P lo hi h hp,
        bsearchC_true_fst (fun i => (P i).1) lo hi h hp,
        bsearchC_true_snd (fun i => (P i).1) lo hi h hp]
      refine ⟨i1, ?_⟩
      rw [hadd, Nat.add_mul, Nat.one_mul]
      have := hb (lo + (hi - lo) / 2)
      omega
    · have hpf : (P (lo + (hi - lo) / 2)).1 = false := by simpa using hp
      obtain ⟨i1, i2⟩ := ih (lo + (hi - lo) / 2 - lo) (by omega) lo (lo + (hi - lo) / 2) rfl
      rw [bsearchK_false_fst P lo hi h hpf, bsearchK_false_snd P lo hi h hpf,
        bsearchC_false_fst (fun i => (P i).1) lo hi h hpf,
        bsearchC_false_snd (fun i => (P i).1) lo hi h hpf]
      refine ⟨i1, ?_⟩
      rw [hadd, Nat.add_mul, Nat.one_mul]
      have := hb (lo + (hi - lo) / 2)
      omega
  · rw [bsearchK_nil P lo hi h, bsearchC_nil (fun i => (P i).1) lo hi h]
    refine ⟨rfl, ?_⟩
    simp [hz]

end DynApproxIdx.Main.DescLCE

namespace DynApproxIdx.Main.DescLCE
open DynApproxIdx.Main.ErrataCosts DynApproxIdx.Main.ErrataDivergence
open DynApproxIdx.Main.ErrataBuckets (Entry)
open DynApproxIdx.Main.StaticRank (intervals)
open DynApproxIdx.Main.StaticErrataOracleIndex.S2b
  (lexLe isPre cls cls_mono clsBlk fBlk split3_cls sortRows sortRows_pairwise zeroEmitD zeroLabD)

theorem isPreW_eq_isPre : ∀ p s : Word, isPreW p s = isPre p s
  | [], s => by simp [isPreW, isPre]
  | a :: p, [] => by simp [isPreW, isPre]
  | a :: p, b :: s => by simp [isPreW, isPre, isPreW_eq_isPre p s]

theorem clsW_eq_cls (p s : Word) : clsW p s = cls p s := by
  unfold clsW cls
  rw [isPreW_eq_isPre]

theorem sorted_cls_pairwise (P : Word) (xs : List Entry) :
    (sortRows xs).Pairwise (fun x y => cls P x.2 ≤ cls P y.2) :=
  (sortRows_pairwise xs).imp (fun h => cls_mono P _ _ h)

theorem rowDesc_of_getElem? (T : List (ℕ × Desc)) (i : ℕ) (r : ℕ × Desc) (h : T[i]? = some r) :
    rowDesc T i = r.2 := by
  simp [rowDesc, h]

theorem rowDesc_of_none (T : List (ℕ × Desc)) (i : ℕ) (h : T[i]? = none) : rowDesc T i = [] := by
  simp [rowDesc, h]

theorem rowDesc_length_le (T : List (ℕ × Desc)) (m : ℕ) (hm : ∀ r ∈ T, r.2.length ≤ m)
    (i : ℕ) : (rowDesc T i).length ≤ m := by
  rcases h : T[i]? with _ | r
  · rw [rowDesc_of_none T i h]; simp
  · rw [rowDesc_of_getElem? T i r h]
    exact hm r (List.mem_of_getElem? h)

theorem rowDesc_valid (src : ℕ → List ℕ) (T : List (ℕ × Desc)) (hT : ∀ r ∈ T, r.2.Valid src)
    (i : ℕ) : (rowDesc T i).Valid src := by
  rcases h : T[i]? with _ | r
  · rw [rowDesc_of_none T i h]
    exact fun s hs => by simp at hs
  · rw [rowDesc_of_getElem? T i r h]
    exact hT r (List.mem_of_getElem? h)

theorem rowsOf_getElem? (src : ℕ → List ℕ) (T : List (ℕ × Desc)) (i : ℕ) (x : ℕ × List ℕ)
    (hx : (rowsOf src T)[i]? = some x) :
    ∃ r, T[i]? = some r ∧ x = (r.1, r.2.word src) := by
  unfold rowsOf at hx
  rw [List.getElem?_map, Option.map_eq_some_iff] at hx
  obtain ⟨r, hr, hrx⟩ := hx
  exact ⟨r, hr, hrx.symm⟩

theorem rowsOf_length (src : ℕ → List ℕ) (T : List (ℕ × Desc)) :
    (rowsOf src T).length = T.length := by
  simp [rowsOf]

theorem PCls_fst (src : ℕ → List ℕ) (p : Desc) (P : Word) (hp : p.Valid src)
    (hpw : p.word src = P) (T : List (ℕ × Desc)) (hT : ∀ r ∈ T, r.2.Valid src)
    (le i : ℕ) (x : ℕ × List ℕ) (hx : (rowsOf src T)[i]? = some x) :
    (PCls src p T le i).1 = decide (cls P x.2 ≤ le) := by
  obtain ⟨r, hr, rfl⟩ := rowsOf_getElem? src T i x hx
  have hv : (rowDesc T i).Valid src := rowDesc_valid src T hT i
  have e : rowDesc T i = r.2 := rowDesc_of_getElem? T i r hr
  show decide ((clsC src p (rowDesc T i)).1 ≤ le) = decide (cls P (r.2.word src) ≤ le)
  rw [clsC_val src p (rowDesc T i) hp hv, clsW_eq_cls, hpw, e]

theorem filter_len_of_first {α : Type} (Q : α → Bool) :
    ∀ (L : List α) (r : ℕ), r ≤ L.length →
      (∀ j, j < r → ∃ x, L[j]? = some x ∧ Q x = true) →
      (∀ j, r ≤ j → ∀ x, L[j]? = some x → Q x = false) →
      (L.filter Q).length = r := by
  intro L
  induction L with
  | nil =>
    intro r hr _ _
    simp at hr
    simp [hr]
  | cons x L ih =>
    intro r hr h1 h2
    cases r with
    | zero =>
      have hx : Q x = false := h2 0 (Nat.le_refl 0) x (by simp)
      have hL : ∀ y ∈ L, Q y = false := by
        intro y hy
        obtain ⟨n, hn⟩ := List.mem_iff_getElem?.mp hy
        exact h2 (n + 1) (by omega) y (by simpa using hn)
      have hnil : L.filter Q = [] := by
        rw [List.filter_eq_nil_iff]
        intro a ha
        simp [hL a ha]
      simp [List.filter_cons, hx, hnil]
    | succ r' =>
      obtain ⟨x', hx', hqx⟩ := h1 0 (by omega)
      have hxx : x = x' := by simpa using hx'
      subst hxx
      have ih' := ih r' (by simp at hr; omega)
        (fun j hj => by
          obtain ⟨y, hy, hq⟩ := h1 (j + 1) (by omega)
          exact ⟨y, by simpa using hy, hq⟩)
        (fun j hj y hy => h2 (j + 1) (by omega) y (by simpa using hy))
      simp [List.filter_cons, hqx, ih']

theorem search_eq_filter_len (src : ℕ → List ℕ) (p : Desc) (P : Word) (hp : p.Valid src)
    (hpw : p.word src = P) (T : List (ℕ × Desc)) (hT : ∀ r ∈ T, r.2.Valid src)
    (xs : List Entry) (hs : rowsOf src T = sortRows xs) (le : ℕ) :
    (bsearchC (fun i => (PCls src p T le i).1) 0 T.length).1 =
      ((sortRows xs).filter (fun e => decide (cls P e.2 ≤ le))).length := by
  have hpair := sorted_cls_pairwise P xs
  generalize hL : sortRows xs = L at hs hpair ⊢
  have hn : L.length = T.length := by rw [← hs]; exact rowsOf_length src T
  have fact : ∀ i x, L[i]? = some x → (PCls src p T le i).1 = decide (cls P x.2 ≤ le) := by
    intro i x hx
    rw [← hs] at hx
    exact PCls_fst src p P hp hpw T hT le i x hx
  have mono : ∀ i j, 0 ≤ i → i ≤ j → j < T.length →
      (PCls src p T le j).1 = true → (PCls src p T le i).1 = true := by
    intro i j _ hij hj hpj
    have hjL : j < L.length := by omega
    have hiL : i < L.length := by omega
    have hxj : L[j]? = some L[j] := List.getElem?_eq_getElem hjL
    have hxi : L[i]? = some L[i] := List.getElem?_eq_getElem hiL
    rw [fact j _ hxj] at hpj
    rw [fact i _ hxi]
    simp only [decide_eq_true_eq] at hpj ⊢
    rcases Nat.eq_or_lt_of_le hij with h | h
    · subst h
      exact hpj
    · have hc : cls P L[i].2 ≤ cls P L[j].2 :=
        List.pairwise_iff_getElem.mp hpair i j hiL hjL h
      omega
  obtain ⟨_, hr_le, hpre, hfirst⟩ :=
    bsearchC_spec (fun i => (PCls src p T le i).1) (T.length - 0) 0 T.length rfl
      (Nat.zero_le _) mono
  generalize hr : (bsearchC (fun i => (PCls src p T le i).1) 0 T.length).1 = r at hr_le hpre hfirst ⊢
  symm
  refine filter_len_of_first (fun e : ℕ × List ℕ => decide (cls P e.2 ≤ le)) L r
    (by omega) ?_ ?_
  · intro j hj
    have hjL : j < L.length := by omega
    refine ⟨L[j], List.getElem?_eq_getElem hjL, ?_⟩
    have h1 : (PCls src p T le j).1 = true := hpre j (Nat.zero_le _) hj
    rw [fact j _ (List.getElem?_eq_getElem hjL)] at h1
    exact h1
  · intro j hj x hx
    obtain ⟨hjL, _⟩ := List.getElem?_eq_some_iff.mp hx
    by_contra hne
    have hq : cls P x.2 ≤ le := by simpa using hne
    have hPj : (PCls src p T le j).1 = true := by
      rw [fact j x hx]
      simpa using hq
    have hrj := mono r j (Nat.zero_le _) hj (by omega) hPj
    have hf : (PCls src p T le r).1 = false := hfirst (by omega)
    rw [hf] at hrj
    exact absurd hrj (by simp)

theorem filter_len_le0 (P : Word) (L : List Entry) :
    (L.filter (fun e => decide (cls P e.2 ≤ 0))).length = (clsBlk P 0 L).length := by
  have h : L.filter (fun e => decide (cls P e.2 ≤ 0)) =
      L.filter (fun e => decide (cls P e.2 = 0)) :=
    List.filter_congr (fun e _ => by simp)
  have h2 : L.filter (fun e => decide (cls P e.2 = 0)) = clsBlk P 0 L := rfl
  rw [h, h2]

theorem filter_len_le1 (P : Word) (L : List Entry)
    (hL : L.Pairwise (fun x y => cls P x.2 ≤ cls P y.2)) :
    (L.filter (fun e => decide (cls P e.2 ≤ 1))).length =
      (clsBlk P 0 L).length + (clsBlk P 1 L).length := by
  have hs3 := split3_cls P L hL
  have f0 : (clsBlk P 0 L).filter (fun e => decide (cls P e.2 ≤ 1)) = clsBlk P 0 L := by
    rw [List.filter_eq_self]
    intro a ha
    unfold clsBlk fBlk at ha
    have h := (List.mem_filter.mp ha).2
    simp only [decide_eq_true_eq] at h
    simp [h]
  have f1 : (clsBlk P 1 L).filter (fun e => decide (cls P e.2 ≤ 1)) = clsBlk P 1 L := by
    rw [List.filter_eq_self]
    intro a ha
    unfold clsBlk fBlk at ha
    have h := (List.mem_filter.mp ha).2
    simp only [decide_eq_true_eq] at h
    simp [h]
  have f2 : (clsBlk P 2 L).filter (fun e => decide (cls P e.2 ≤ 1)) = [] := by
    rw [List.filter_eq_nil_iff]
    intro a ha
    unfold clsBlk fBlk at ha
    have h := (List.mem_filter.mp ha).2
    simp only [decide_eq_true_eq] at h
    simp [h]
  have e : L.filter (fun e => decide (cls P e.2 ≤ 1)) = clsBlk P 0 L ++ clsBlk P 1 L := by
    conv_lhs => rw [hs3]
    rw [List.filter_append, List.filter_append, f0, f1, f2, List.append_nil]
  rw [e, List.length_append]

theorem zeroLoK_fst (src : ℕ → List ℕ) (p : Desc) (T : List (ℕ × Desc)) :
    (zeroLoK src p T).1 = (bsearchC (fun i => (PCls src p T 0 i).1) 0 T.length).1 :=
  (bsearchK_link (PCls src p T 0) (fun _ => 0) (by intro x y; rfl) rfl 0
    (fun _ => Nat.le_refl 0) (T.length - 0) 0 T.length rfl).1

theorem zeroHiK_fst (src : ℕ → List ℕ) (p : Desc) (T : List (ℕ × Desc)) :
    (zeroHiK src p T).1 = (bsearchC (fun i => (PCls src p T 1 i).1) 0 T.length).1 :=
  (bsearchK_link (PCls src p T 1) (fun _ => 0) (by intro x y; rfl) rfl 0
    (fun _ => Nat.le_refl 0) (T.length - 0) 0 T.length rfl).1

theorem zeroLo_val (src : ℕ → List ℕ) (p : Desc) (P : Word) (hp : p.Valid src)
    (hpw : p.word src = P) (T : List (ℕ × Desc)) (hT : ∀ r ∈ T, r.2.Valid src)
    (xs : List Entry) (hs : rowsOf src T = sortRows xs) :
    (zeroLoK src p T).1 = (clsBlk P 0 (sortRows xs)).length := by
  rw [zeroLoK_fst, search_eq_filter_len src p P hp hpw T hT xs hs 0]
  exact filter_len_le0 P (sortRows xs)

theorem zeroHi_val (src : ℕ → List ℕ) (p : Desc) (P : Word) (hp : p.Valid src)
    (hpw : p.word src = P) (T : List (ℕ × Desc)) (hT : ∀ r ∈ T, r.2.Valid src)
    (xs : List Entry) (hs : rowsOf src T = sortRows xs) :
    (zeroHiK src p T).1 = (clsBlk P 0 (sortRows xs)).length + (clsBlk P 1 (sortRows xs)).length := by
  rw [zeroHiK_fst, search_eq_filter_len src p P hp hpw T hT xs hs 1]
  exact filter_len_le1 P (sortRows xs) (sorted_cls_pairwise P xs)

theorem zeroEmitD_via_search (src : ℕ → List ℕ) (p : Desc) (P : Word) (hp : p.Valid src)
    (hpw : p.word src = P) (T : List (ℕ × Desc)) (hT : ∀ r ∈ T, r.2.Valid src)
    (xs : List Entry) (hs : rowsOf src T = sortRows xs) :
    zeroEmitD P xs = intervals (zeroLoK src p T).1 ((zeroHiK src p T).1 - (zeroLoK src p T).1) := by
  unfold zeroEmitD
  rw [zeroLo_val src p P hp hpw T hT xs hs, zeroHi_val src p P hp hpw T hT xs hs,
    Nat.add_sub_cancel_left]

theorem zeroSpec_transport (src : ℕ → List ℕ) (p : Desc) (P : Word) (hp : p.Valid src)
    (hpw : p.word src = P) (T : List (ℕ × Desc)) (hT : ∀ r ∈ T, r.2.Valid src)
    (xs : List Entry) (hs : rowsOf src T = sortRows xs) {Φ : _ → Prop}
    (h : Φ (zeroEmitD P xs)) :
    Φ (intervals (zeroLoK src p T).1 ((zeroHiK src p T).1 - (zeroLoK src p T).1)) := by
  rw [← zeroEmitD_via_search src p P hp hpw T hT xs hs]
  exact h

theorem intervals_length_le (s c : ℕ) : (intervals s c).length ≤ 1 := by
  unfold intervals
  split <;> simp

theorem cls_congr_of_eq (P : Word) (s t : Word) (h : s = t) : cls P s = cls P t := by
  rw [h]

theorem zeroSearch_evals (src : ℕ → List ℕ) (p : Desc) (T : List (ℕ × Desc)) (le : ℕ) :
    (bsearchC (fun i => (PCls src p T le i).1) 0 T.length).2 ≤ Nat.log 2 T.length + 1 := by
  have h := bsearchC_count_log (fun i => (PCls src p T le i).1) 0 T.length
  simpa using h

theorem zeroSearch_probes (src : ℕ → List ℕ) (p : Desc) (T : List (ℕ × Desc)) (m : ℕ)
    (hm : ∀ r ∈ T, r.2.length ≤ m) (le : ℕ) :
    (bsearchK (PCls src p T le) 0 T.length).2.lce + (bsearchK (PCls src p T le) 0 T.length).2.letter
      ≤ (Nat.log 2 T.length + 1) * (p.length + m + 2) := by
  have hb : ∀ i, (fun c : Cost => c.lce + c.letter) (PCls src p T le i).2 ≤ p.length + m + 2 := by
    intro i
    have h := (clsC_CostLe src p (rowDesc T i)).2.1
    have h2 := rowDesc_length_le T m hm i
    show (clsC src p (rowDesc T i)).2.lce + (clsC src p (rowDesc T i)).2.letter ≤ _
    omega
  have link := (bsearchK_link (PCls src p T le) (fun c : Cost => c.lce + c.letter)
      (by intro x y; simp only [Cost.add]; omega) (by simp [Cost.zero]) (p.length + m + 2) hb
      (T.length - 0) 0 T.length rfl).2
  have cnt := zeroSearch_evals src p T le
  exact le_trans link (Nat.mul_le_mul_right _ cnt)

theorem zeroSearch_loops (src : ℕ → List ℕ) (p : Desc) (T : List (ℕ × Desc)) (m : ℕ)
    (hm : ∀ r ∈ T, r.2.length ≤ m) (le : ℕ) :
    (bsearchK (PCls src p T le) 0 T.length).2.iter + (bsearchK (PCls src p T le) 0 T.length).2.outer
      ≤ (Nat.log 2 T.length + 1) * (3 * p.length + 2 * m) := by
  have hb : ∀ i, (fun c : Cost => c.iter + c.outer) (PCls src p T le i).2 ≤ 3 * p.length + 2 * m := by
    intro i
    have h := clsC_CostLe src p (rowDesc T i)
    have h2 := rowDesc_length_le T m hm i
    obtain ⟨_, _, h3, h4⟩ := h
    show (clsC src p (rowDesc T i)).2.iter + (clsC src p (rowDesc T i)).2.outer ≤ _
    omega
  have link := (bsearchK_link (PCls src p T le) (fun c : Cost => c.iter + c.outer)
      (by intro x y; simp only [Cost.add]; omega) (by simp [Cost.zero]) (3 * p.length + 2 * m) hb
      (T.length - 0) 0 T.length rfl).2
  have cnt := zeroSearch_evals src p T le
  exact le_trans link (Nat.mul_le_mul_right _ cnt)

theorem rowsOf_sortRowsD (src : ℕ → List ℕ) (T0 : List (ℕ × Desc))
    (hT0 : ∀ r ∈ T0, r.2.Valid src) :
    rowsOf src (sortRowsD src T0) = sortRows (rowsOf src T0) := by
  unfold rowsOf sortRowsD sortRows
  exact List.map_mergeSort (r := fun a b : ℕ × Desc => lexLeD src a.2 b.2)
    (s := fun a b : ℕ × List ℕ => lexLe a.2 b.2) (f := fun r => (r.1, r.2.word src)) (l := T0)
    (fun a ha b hb => lexLeD_eq src a.2 b.2 (hT0 a ha) (hT0 b hb))

theorem sortRowsD_valid (src : ℕ → List ℕ) (T0 : List (ℕ × Desc))
    (hT0 : ∀ r ∈ T0, r.2.Valid src) : ∀ r ∈ sortRowsD src T0, r.2.Valid src := by
  intro r hr
  have h := (List.mergeSort_perm T0 (fun a b : ℕ × Desc => lexLeD src a.2 b.2)).mem_iff.mp hr
  exact hT0 r h

theorem sortRowsD_length_le (src : ℕ → List ℕ) (T0 : List (ℕ × Desc)) (m : ℕ)
    (hm : ∀ r ∈ T0, r.2.length ≤ m) : ∀ r ∈ sortRowsD src T0, r.2.length ≤ m := by
  intro r hr
  have h := (List.mergeSort_perm T0 (fun a b : ℕ × Desc => lexLeD src a.2 b.2)).mem_iff.mp hr
  exact hm r h

theorem zeroEmitD_via_sorted_build (src : ℕ → List ℕ) (p : Desc) (P : Word) (hp : p.Valid src)
    (hpw : p.word src = P) (T0 : List (ℕ × Desc)) (hT0 : ∀ r ∈ T0, r.2.Valid src)
    (xs : List Entry) (hxs : rowsOf src T0 = xs) :
    zeroEmitD P xs =
      intervals (zeroLoK src p (sortRowsD src T0)).1
        ((zeroHiK src p (sortRowsD src T0)).1 - (zeroLoK src p (sortRowsD src T0)).1) := by
  apply zeroEmitD_via_search src p P hp hpw (sortRowsD src T0) (sortRowsD_valid src T0 hT0) xs
  rw [rowsOf_sortRowsD src T0 hT0, hxs]

end DynApproxIdx.Main.DescLCE

namespace DynApproxIdx.Main.DescLCE
open DynApproxIdx.Main.ErrataCosts DynApproxIdx.Main.ErrataDivergence
open DynApproxIdx.Main.StaticRank (intervals)
open DynApproxIdx.Main.StaticErrataOracleIndex.S2b

theorem zeroSearch_length_free (src : ℕ → List ℕ) (p : Desc) (T : List (ℕ × Desc)) (le : ℕ) :
    (bsearchK (PCls src p T le) 0 T.length).2.len = 0 := by
  have hb : ∀ i, (PCls src p T le i).2.len ≤ 0 := by
    intro i
    exact (clsC_CostLe src p (rowDesc T i)).1.le
  have h := (bsearchK_link (PCls src p T le) Cost.len (fun _ _ => rfl) rfl 0 hb
    (T.length - 0) 0 T.length rfl).2
  simpa using h

theorem searchCost_bound (src : ℕ → List ℕ) (p : Desc) (T : List (ℕ × Desc)) (m : ℕ)
    (hm : ∀ r ∈ T, r.2.length ≤ m) :
    (searchCost src p T).len = 0 ∧
    (searchCost src p T).probes ≤ 2 * ((Nat.log 2 T.length + 1) * (p.length + m + 2)) ∧
    (searchCost src p T).loops ≤ 2 * ((Nat.log 2 T.length + 1) * (3 * p.length + 2 * m)) := by
  have l := zeroSearch_length_free src p T 0
  have h := zeroSearch_length_free src p T 1
  have a := zeroSearch_probes src p T m hm 0
  have b := zeroSearch_probes src p T m hm 1
  have c := zeroSearch_loops src p T m hm 0
  have d := zeroSearch_loops src p T m hm 1
  simp only [searchCost, Cost.probes, Cost.loops, Cost.add, zeroLoK, zeroHiK]
  exact ⟨by omega, by omega, by omega⟩

theorem sorted_descriptor_query (src : ℕ → List ℕ) (p : Desc) (T : List (ℕ × Desc)) (m : ℕ)
    (hp : Desc.Valid src p) (hT : ∀ r ∈ T, Desc.Valid src r.2 ∧ r.2.length ≤ m) :
    let S := sortRowsD src T
    S.map Prod.fst = zeroLabD (rowsOf src T) ∧
    intervals (zeroLoK src p S).1 ((zeroHiK src p S).1 - (zeroLoK src p S).1) =
      zeroEmitD (Desc.word src p) (rowsOf src T) ∧
    (searchCost src p S).len = 0 ∧
    (searchCost src p S).probes ≤ 2 * ((Nat.log 2 T.length + 1) * (p.length + m + 2)) ∧
    (searchCost src p S).loops ≤ 2 * ((Nat.log 2 T.length + 1) * (3 * p.length + 2 * m)) := by
  have hv := fun r hr => (hT r hr).1
  have he : (sortRowsD src T).length = T.length := by simp [sortRowsD]
  refine ⟨?_, (zeroEmitD_via_sorted_build src p _ hp rfl T hv _ rfl).symm, ?_⟩
  · unfold zeroLabD
    rw [← rowsOf_sortRowsD src T hv]
    simp [rowsOf, Function.comp_def]
  · have b := searchCost_bound src p (sortRowsD src T) m
      (sortRowsD_length_le src T m (fun r hr => (hT r hr).2))
    rw [he] at b
    exact b

end DynApproxIdx.Main.DescLCE
open DynApproxIdx.Main DynApproxIdx.Main.ErrataCosts DynApproxIdx.Main.ErrataDivergence DynApproxIdx.Main.DescLCE
open DynApproxIdx.Main.StaticRank (intervals)
open DynApproxIdx.Main.StaticErrataOracleIndex.S2b

theorem solution :
  (∀ (src : ℕ → List ℕ) (D E : Desc), Desc.Valid src D → Desc.Valid src E →
    (lexLeC src D E).1 = lexLe (Desc.word src D) (Desc.word src E) ∧
    (isPreC src D E).1 = isPre (Desc.word src D) (Desc.word src E) ∧
    (clsC src D E).1 = cls (Desc.word src D) (Desc.word src E)) ∧
  (∀ (src : ℕ → List ℕ) (D E : Desc),
    CostLe (lexLeC src D E).2 (D.length + E.length + 2) (2 * (D.length + E.length)) D.length ∧
    CostLe (isPreC src D E).2 (D.length + E.length) (D.length + E.length) D.length ∧
    CostLe (clsC src D E).2 (D.length + E.length + 2) (2 * (D.length + E.length)) D.length) ∧
  (∀ (src : ℕ → List ℕ) (p : Desc) (T : List (ℕ × Desc)) (m : ℕ),
    Desc.Valid src p → (∀ r ∈ T, Desc.Valid src r.2 ∧ r.2.length ≤ m) →
    let S := sortRowsD src T
    S.map Prod.fst = zeroLabD (rowsOf src T) ∧
    intervals (zeroLoK src p S).1 ((zeroHiK src p S).1 - (zeroLoK src p S).1) =
      zeroEmitD (Desc.word src p) (rowsOf src T) ∧
    (searchCost src p S).len = 0 ∧
    (searchCost src p S).probes ≤ 2 * ((Nat.log 2 T.length + 1) * (p.length + m + 2)) ∧
    (searchCost src p S).loops ≤ 2 * ((Nat.log 2 T.length + 1) * (3 * p.length + 2 * m))) := by
  refine ⟨?_, ?_, sorted_descriptor_query⟩
  · intro src D E hd he
    exact ⟨lexLeC_val src D E hd he, (isPreC_val src D E hd he).trans (isPreW_eq_isPre _ _),
      (clsC_val src D E hd he).trans (clsW_eq_cls _ _)⟩
  · intro src D E
    exact ⟨lexLeC_CostLe src D E, isPreC_CostLe src D E, clsC_CostLe src D E⟩
