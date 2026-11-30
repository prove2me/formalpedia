-- Prove2me | Definitions.hex_9d.hex_31.Def_CB_72
-- name    : CB_72
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-29T03:53:53.845862+00:00
-- url     : https://prove2.me/theorems/9d311c80-f355-5982-b415-52d2405a3618
-- title:
--   Coordinating Boundaries library, part 72
-- statement:
--   Part of the formal library for the mission *Coordinating Boundaries: Improved Approximation Algorithms for Unweighted Non-Preemptive Throughput Maximization* (Tong–Xu). This unit concatenates the Lean modules `Solutions.CC.DP` in dependency order (each in its own section). They provide the algorithmic components (polynomial-time list programs over Complexitylib encodings, the word-RAM bridge, LP solving, sampling and rounding lemmas) used in the proof of Theorem 1.1. It imports `Definitions.Def_CB_71`.
-- source:
--   Tong–Xu, Coordinating Boundaries (mission resources); modules listed in the description

import Definitions.hex_8f.hex_e8.Def_CB_71

section
open Classical
namespace CoordBoundaries.Throughput.CC
open Alg Alg.Exact Smp
variable (L : LInst) (K : ℕ) (col : List ℕ)
theorem tabF_succ (N : ℕ) : tabF L K col (N + 1) = tabF L K col N ++ [valAt L K col (tabF L K col N) N] := by
  simp [tabF, List.range_succ, List.foldl_append]
theorem tabF_length (N : ℕ) : (tabF L K col N).length = N := by
  induction N with
  | zero => simp [tabF]
  | succ N ih => rw [tabF_succ, List.length_append, ih]; simp
def E (S : ℕ) : Option St := valAt L K col (tabF L K col S) S
theorem tabF_getD (N S : ℕ) : (tabF L K col N).getD S none = if S < N then E L K col S else none := by
  induction N with
  | zero => simp [tabF]
  | succ N ih =>
    rw [tabF_succ]
    by_cases hS : S < N
    · rw [List.getD_append _ _ _ _ (by rw [tabF_length]; exact hS), ih, if_pos hS, if_pos (by omega)]
    · by_cases hSN : S = N
      · subst hSN
        rw [List.getD_append_right _ _ _ _ (by rw [tabF_length]), tabF_length]
        simp [E]
      · rw [List.getD_eq_default _ _ (by rw [List.length_append, tabF_length]; simp; omega)]
        rw [if_neg (by omega)]
def lexLe (a b : St) : Prop := a.1 < b.1 ∨ (a.1 = b.1 ∧ a.2.1 ≤ b.2.1)
theorem lexLe_refl (a : St) : lexLe a a := Or.inr ⟨rfl, le_rfl⟩
theorem lexLe_trans {a b c : St} (h1 : lexLe a b) (h2 : lexLe b c) : lexLe a c := by
  unfold lexLe at *; omega
theorem keyLt_spec (a b : St) : keyLt a b = true ↔ (a.1 < b.1 ∨ (a.1 = b.1 ∧ a.2.1 < b.2.1)) := by
  simp [keyLt]
theorem pickB_cases (b c : Option St) : pickB b c = b ∨ pickB b c = c := by
  rcases c with _ | c
  · simp [pickB]
  · rcases b with _ | b
    · simp [pickB]
    · simp only [pickB, Option.elim]
      split_ifs <;> simp
theorem pickB_some_cand (b : Option St) (c : St) :
    ∃ r, pickB b (some c) = some r ∧ lexLe r c ∧ ∀ x, b = some x → lexLe r x := by
  rcases b with _ | b
  · exact ⟨c, rfl, lexLe_refl c, by simp⟩
  · simp only [pickB, Option.elim]
    by_cases h : keyLt c b = true
    · rw [if_pos h]
      refine ⟨c, rfl, lexLe_refl c, ?_⟩
      intro x hx; cases hx
      have := (keyLt_spec c b).1 h
      unfold lexLe; omega
    · rw [if_neg h]
      refine ⟨b, rfl, ?_, ?_⟩
      · have : ¬ (c.1 < b.1 ∨ (c.1 = b.1 ∧ c.2.1 < b.2.1)) := fun h' => h ((keyLt_spec c b).2 h')
        unfold lexLe; omega
      · intro x hx; cases hx; exact lexLe_refl _
theorem pickB_some_best (b : St) (c : Option St) :
    ∃ r, pickB (some b) c = some r ∧ lexLe r b := by
  rcases c with _ | c
  · exact ⟨b, rfl, lexLe_refl b⟩
  · obtain ⟨r, h1, -, h3⟩ := pickB_some_cand (some b) c
    exact ⟨r, h1, h3 b rfl⟩
theorem pick_fold (f : ℕ → Option St) :
    ∀ (l : List ℕ) (init : Option St),
      (l.foldl (fun b j => pickB b (f j)) init = init ∨
        ∃ j ∈ l, l.foldl (fun b j => pickB b (f j)) init = f j) ∧
      (∀ j ∈ l, ∀ c, f j = some c → ∃ r, l.foldl (fun b j => pickB b (f j)) init = some r ∧ lexLe r c) ∧
      (∀ c, init = some c → ∃ r, l.foldl (fun b j => pickB b (f j)) init = some r ∧ lexLe r c)
  | [], init => ⟨Or.inl rfl, by simp, fun c hc => ⟨c, hc, lexLe_refl c⟩⟩
  | a :: l, init => by
    obtain ⟨h1, h2, h3⟩ := pick_fold f l (pickB init (f a))
    simp only [List.foldl_cons]
    refine ⟨?_, ?_, ?_⟩
    · rcases h1 with h | ⟨j, hj, h⟩
      · rcases pickB_cases init (f a) with h' | h'
        · left; rw [h, h']
        · right; exact ⟨a, by simp, by rw [h, h']⟩
      · right; exact ⟨j, by simp [hj], h⟩
    · intro j hj c hc
      rcases List.mem_cons.1 hj with rfl | hj
      · obtain ⟨r, hr, hrc, -⟩ := pickB_some_cand init c
        rw [← hc] at hr
        obtain ⟨r', hr', hr'r⟩ := h3 r hr
        exact ⟨r', hr', lexLe_trans hr'r hrc⟩
      · exact h2 j hj c hc
    · intro c hc
      subst hc
      obtain ⟨r, hr, hrc⟩ := pickB_some_best c (f a)
      obtain ⟨r', hr', hr'r⟩ := h3 r hr
      exact ⟨r', hr', lexLe_trans hr'r hrc⟩
theorem xor_two_pow_lt {S c : ℕ} (h : S.testBit c = true) : S ^^^ 2 ^ c < S := by
  refine Nat.lt_of_testBit c ?_ h ?_
  · rw [Nat.testBit_xor, h, Nat.testBit_two_pow]; simp
  · intro j hj
    rw [Nat.testBit_xor, Nat.testBit_two_pow]
    simp [show c ≠ j by omega]
theorem testBit_xor_two_pow (S c c' : ℕ) :
    (S ^^^ 2 ^ c).testBit c' = (if c' = c then !S.testBit c' else S.testBit c') := by
  rw [Nat.testBit_xor, Nat.testBit_two_pow]
  by_cases h : c' = c
  · subst h; simp
  · rw [if_neg h]; simp [Ne.symm h]
def EntryInv (S : ℕ) (st : St) : Prop :=
  (st.2.2.map (fun t => colr K col t.1)).Nodup ∧
  (∀ c, c ∈ st.2.2.map (fun t => colr K col t.1) ↔ (c < K ∧ S.testBit c = true)) ∧
  (∀ t ∈ st.2.2, t.1 < L.2.length ∧ t.2.1 ≤ st.1 ∧ (job L t.1).2.1 ≤ t.2.2 ∧
      t.2.2 + (job L t.1).1 ≤ (job L t.1).2.2 ∧ (t.2.1 = st.1 → t.2.2 + (job L t.1).1 ≤ st.2.1)) ∧
  st.1 < L.1 ∧
  st.2.2.Pairwise (fun t u => t.2.1 = u.2.1 → t.2.2 + (job L t.1).1 ≤ u.2.2)
theorem ext_inv {S j : ℕ} {st st' : St} (hinv : EntryInv L K col (S ^^^ 2 ^ colr K col j) st)
    (hj : j < L.2.length) (hc : colr K col j < K) (hS : S.testBit (colr K col j) = true)
    (he : ext L st j = some st') : EntryInv L K col S st' := by
  obtain ⟨hnd, hmem, hall, hm, hpw⟩ := hinv
  set c := colr K col j with hcdef
  have hcnot : c ∉ st.2.2.map (fun t => colr K col t.1) := by
    intro h
    have := ((hmem c).1 h).2
    rw [testBit_xor_two_pow, if_pos rfl, hS] at this
    simp at this
  have hmem' : ∀ c', c' ∈ st.2.2.map (fun t => colr K col t.1) ++ [c] ↔ (c' < K ∧ S.testBit c' = true) := by
    intro c'
    rw [List.mem_append, hmem c', List.mem_singleton, testBit_xor_two_pow]
    by_cases h : c' = c
    · subst h; simp [hc, hS]
    · simp [h]
  unfold ext at he
  split_ifs at he with h1 h2
  · cases he
    refine ⟨?_, ?_, ?_, hm, ?_⟩
    · simp only [List.map_append, List.map_singleton]
      exact List.nodup_append.2 ⟨hnd, List.nodup_singleton _, by
        intro a ha b hb; rw [List.mem_singleton] at hb; subst hb; intro hab; subst hab; exact hcnot ha⟩
    · simp only [List.map_append, List.map_singleton]; exact hmem'
    · intro t ht
      rcases List.mem_append.1 ht with ht | ht
      · obtain ⟨a1, a2, a3, a4, a5⟩ := hall t ht
        refine ⟨a1, a2, a3, a4, fun h => ?_⟩
        have := a5 h; have := le_max_left st.2.1 (job L j).2.1; simp only; omega
      · rw [List.mem_singleton] at ht; subst ht
        simp only
        refine ⟨hj, le_rfl, le_max_right _ _, h1, fun _ => le_rfl⟩
    · rw [List.pairwise_append]
      refine ⟨hpw, List.pairwise_singleton _ _, ?_⟩
      intro t ht u hu hq
      rw [List.mem_singleton] at hu; subst hu
      obtain ⟨-, -, -, -, a5⟩ := hall t ht
      have := a5 hq; simp only at this ⊢; omega
  · cases he
    obtain ⟨h2a, h2b⟩ := h2
    refine ⟨?_, ?_, ?_, h2a, ?_⟩
    · simp only [List.map_append, List.map_singleton]
      exact List.nodup_append.2 ⟨hnd, List.nodup_singleton _, by
        intro a ha b hb; rw [List.mem_singleton] at hb; subst hb; intro hab; subst hab; exact hcnot ha⟩
    · simp only [List.map_append, List.map_singleton]; exact hmem'
    · intro t ht
      rcases List.mem_append.1 ht with ht | ht
      · obtain ⟨a1, a2, a3, a4, -⟩ := hall t ht
        refine ⟨a1, by simp only; omega, a3, a4, fun h => ?_⟩
        simp only at h; omega
      · rw [List.mem_singleton] at ht; subst ht
        exact ⟨hj, le_rfl, le_rfl, h2b, fun _ => le_rfl⟩
    · rw [List.pairwise_append]
      refine ⟨hpw, List.pairwise_singleton _ _, ?_⟩
      intro t ht u hu hq
      rw [List.mem_singleton] at hu; subst hu
      obtain ⟨-, a2, -, -, -⟩ := hall t ht
      simp only at hq; omega
theorem E_sound : ∀ S st, E L K col S = some st → EntryInv L K col S st := by
  intro S
  induction S using Nat.strong_induction_on with
  | _ S ih =>
    intro st hst
    unfold E valAt at hst
    by_cases hS0 : S = 0
    · rw [if_pos hS0] at hst
      subst hS0
      split_ifs at hst with hm
      cases hst
      refine ⟨List.nodup_nil, fun c => by simp [Nat.zero_testBit], by simp, hm, List.Pairwise.nil⟩
    · rw [if_neg hS0] at hst
      obtain ⟨h1, -, -⟩ := pick_fold (candAt L K col (tabF L K col S) S) (List.range L.2.length) none
      rcases h1 with h | ⟨j, hj, h⟩
      · rw [h] at hst; cases hst
      · rw [h] at hst
        unfold candAt at hst
        split_ifs at hst with hcond
        obtain ⟨hc, hS⟩ := hcond
        rw [Option.filter_eq_some_iff] at hst
        obtain ⟨hb, -⟩ := hst
        rw [Option.bind_eq_some_iff] at hb
        obtain ⟨st0, h0, he⟩ := hb
        have hlt := xor_two_pow_lt hS
        rw [tabF_getD, if_pos hlt] at h0
        exact ext_inv L K col (ih _ hlt st0 h0) (List.mem_range.1 hj) hc hS he
end CoordBoundaries.Throughput.CC
end


