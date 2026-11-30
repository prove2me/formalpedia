-- Prove2me | Definitions.hex_5c.hex_33.Def_CB_73
-- name    : CB_73
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-29T04:17:43.791156+00:00
-- url     : https://prove2.me/theorems/5c338aea-ea1e-5ec6-90c8-00d154406646
-- title:
--   Coordinating Boundaries library, part 73
-- statement:
--   Part of the formal library for the mission *Coordinating Boundaries: Improved Approximation Algorithms for Unweighted Non-Preemptive Throughput Maximization* (Tong–Xu). This unit concatenates the Lean modules `Solutions.CC.Complete` in dependency order (each in its own section). They provide the algorithmic components (polynomial-time list programs over Complexitylib encodings, the word-RAM bridge, LP solving, sampling and rounding lemmas) used in the proof of Theorem 1.1. It imports `Definitions.Def_CB_72`.
-- source:
--   Tong–Xu, Coordinating Boundaries (mission resources); modules listed in the description

import Definitions.hex_9d.hex_31.Def_CB_72

section
open Classical
namespace CoordBoundaries.Throughput.CC
open Alg Alg.Exact Smp
theorem fold_better_gen (L : LInst) {α : Type} (g : α → LSched) :
    ∀ (xs : List α) (best : LSched), feasB L best = true →
    feasB L (xs.foldl (fun b t => better L b (g t)) best) = true ∧
    best.length ≤ (xs.foldl (fun b t => better L b (g t)) best).length ∧
    ∀ t ∈ xs, (clean L (g t)).length ≤ (xs.foldl (fun b t => better L b (g t)) best).length
  | [], best, h => by simp [h]
  | t :: xs, best, h => by
    simp only [List.foldl_cons, List.mem_cons]
    obtain ⟨h1, h2, h3⟩ := fold_better_gen L g xs (better L best (g t)) (feasB_better' _ _ _)
    refine ⟨h1, ?_, ?_⟩
    · have := better_ge_left' L best (g t)
      rw [clean_eq L best h] at this
      omega
    · rintro u (rfl | hu)
      · have := better_ge_right' L best (g u); omega
      · exact h3 u hu
theorem job_le_capOf (L : LInst) (j : ℕ) (hj : j < L.2.length) : (job L j).2.2 ≤ capOf L := by
  have h := (capOf_aux L.2 0).2 (L.2[j]) (List.getElem_mem hj)
  unfold job capOf
  rw [List.getD_eq_getElem _ _ hj]
  exact h
variable (L : LInst) (K : ℕ) (col : List ℕ)
theorem feasB_of_inv {S : ℕ} {st : St} (h : EntryInv L K col S st) : feasB L st.2.2 = true := by
  obtain ⟨hnd, -, hall, hm, hpw⟩ := h
  have hnd' : (st.2.2.map (·.1)).Nodup := by
    have : st.2.2.map (fun t => colr K col t.1) = (st.2.2.map (·.1)).map (colr K col) := by
      simp [List.map_map, Function.comp_def]
    rw [this] at hnd
    exact List.Nodup.of_map _ hnd
  unfold feasB
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true]
  refine ⟨⟨hnd', fun t ht => ?_⟩, fun t ht u hu => ?_⟩
  · obtain ⟨h1, h2, h3, h4, -⟩ := hall t ht
    exact ⟨⟨⟨h1, by omega⟩, h3⟩, h4⟩
  · by_cases htu : t.1 = u.1
    · exact Or.inl (Or.inl (Or.inl htu))
    · by_cases hmm : t.2.1 = u.2.1
      · have hne : t ≠ u := fun h => htu (h ▸ rfl)
        rcases pairwise_either hpw t ht u hu hne with h | h
        · exact Or.inl (Or.inr (h hmm))
        · exact Or.inr (h hmm.symm)
      · exact Or.inl (Or.inl (Or.inr hmm))
def ChainOK (ch : List (ℕ × ℕ × ℝ)) : Prop :=
  (∀ a ∈ ch, a.1 < L.2.length ∧ a.2.1 < L.1 ∧ ((job L a.1).2.1 : ℝ) ≤ a.2.2 ∧
      a.2.2 + ((job L a.1).1 : ℝ) ≤ ((job L a.1).2.2 : ℝ)) ∧
  ch.Pairwise (fun a b : ℕ × ℕ × ℝ => a.2.1 ≤ b.2.1 ∧
    (a.2.1 = b.2.1 → a.2.2 + ((job L a.1).1 : ℝ) ≤ b.2.2)) ∧
  (ch.map (fun a => colr K col a.1)).Nodup ∧ (∀ a ∈ ch, colr K col a.1 < K)
def maskOf (cs : List ℕ) : ℕ := cs.foldl (fun S c => S ^^^ 2 ^ c) 0
theorem maskOf_snoc (cs : List ℕ) (c : ℕ) : maskOf (cs ++ [c]) = maskOf cs ^^^ 2 ^ c := by
  simp [maskOf, List.foldl_append]
theorem mask_bits (K : ℕ) : ∀ cs : List ℕ, cs.Nodup → (∀ c ∈ cs, c < K) →
    maskOf cs < 2 ^ K ∧ ∀ c', (maskOf cs).testBit c' = true ↔ c' ∈ cs := by
  intro cs
  induction cs using List.reverseRecOn with
  | nil => intro _ _; simp [maskOf, Nat.zero_testBit]
  | append_singleton cs c ih =>
    intro hnd hlt
    obtain ⟨h1, h2⟩ := ih (hnd.sublist (List.sublist_append_left _ _)) (fun x hx => hlt x (by simp [hx]))
    have hc : c < K := hlt c (by simp)
    have hcn : c ∉ cs := by
      intro h; rw [List.nodup_append] at hnd; exact hnd.2.2 c h c (by simp) rfl
    rw [maskOf_snoc]
    refine ⟨Nat.xor_lt_two_pow h1 (Nat.pow_lt_pow_right (by norm_num) hc), fun c' => ?_⟩
    rw [testBit_xor_two_pow, List.mem_append, List.mem_singleton]
    by_cases h : c' = c
    · subst h
      have := (h2 c').not.2 hcn
      simp [this]
    · simp [h, h2]
def lexLeR (st : St) (a : ℕ × ℕ × ℝ) : Prop :=
  st.1 ≤ a.2.1 ∧ (st.1 = a.2.1 → (st.2.1 : ℝ) ≤ a.2.2 + (job L a.1).1)
theorem ext_chain (st : St) (a : ℕ × ℕ × ℝ) (ha1 : a.2.1 < L.1)
    (ha2 : ((job L a.1).2.1 : ℝ) ≤ a.2.2) (ha3 : a.2.2 + ((job L a.1).1 : ℝ) ≤ ((job L a.1).2.2 : ℝ))
    (H : st.1 ≤ a.2.1 ∧ (st.1 = a.2.1 → (st.2.1 : ℝ) ≤ a.2.2)) :
    ∃ st'', ext L st a.1 = some st'' ∧ lexLeR L st'' a ∧ st''.2.1 ≤ (job L a.1).2.2 := by
  obtain ⟨Hi, Hf⟩ := H
  unfold ext
  by_cases h1 : max st.2.1 (job L a.1).2.1 + (job L a.1).1 ≤ (job L a.1).2.2
  · rw [if_pos h1]
    refine ⟨_, rfl, ⟨Hi, fun hi => ?_⟩, h1⟩
    have hf := Hf hi
    simp only [Nat.cast_add, Nat.cast_max]
    have := max_le hf ha2
    linarith
  · rw [if_neg h1]
    have hne : st.1 ≠ a.2.1 := by
      intro hi
      apply h1
      have hf := Hf hi
      have : ((max st.2.1 (job L a.1).2.1 + (job L a.1).1 : ℕ) : ℝ) ≤ ((job L a.1).2.2 : ℕ) := by
        simp only [Nat.cast_add, Nat.cast_max]
        have := max_le hf ha2
        linarith
      exact_mod_cast this
    have h2 : (job L a.1).2.1 + (job L a.1).1 ≤ (job L a.1).2.2 := by
      have : (((job L a.1).2.1 + (job L a.1).1 : ℕ) : ℝ) ≤ ((job L a.1).2.2 : ℕ) := by
        push_cast; linarith
      exact_mod_cast this
    rw [if_pos ⟨by omega, h2⟩]
    refine ⟨_, rfl, ⟨by simp only; omega, fun _ => ?_⟩, h2⟩
    simp only [Nat.cast_add]; linarith
theorem chainOK_prefix {pre : List (ℕ × ℕ × ℝ)} {a : ℕ × ℕ × ℝ} (h : ChainOK L K col (pre ++ [a])) :
    ChainOK L K col pre := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨fun b hb => h1 b (by simp [hb]), h2.sublist (List.sublist_append_left _ _),
    ?_, fun b hb => h4 b (by simp [hb])⟩
  rw [List.map_append] at h3
  exact h3.sublist (List.sublist_append_left _ _)
theorem chain_complete (hm : 0 < L.1) : ∀ ch : List (ℕ × ℕ × ℝ), ChainOK L K col ch →
    ∃ st, E L K col (maskOf (ch.map (fun a => colr K col a.1))) = some st ∧
      (ch = [] → st = (0, 0, [])) ∧ ∀ a, ch.getLast? = some a → lexLeR L st a := by
  intro ch
  induction ch using List.reverseRecOn with
  | nil =>
    intro _
    refine ⟨(0, 0, []), ?_, fun _ => rfl, by simp⟩
    simp [E, valAt, maskOf, hm]
  | append_singleton pre a ih =>
    intro hok
    obtain ⟨st, hst, hnil, hlast⟩ := ih (chainOK_prefix L K col hok)
    obtain ⟨h1, h2, h3, h4⟩ := hok
    obtain ⟨ha0, ha1, ha2, ha3⟩ := h1 a (by simp)
    set c := colr K col a.1 with hcdef
    set S := maskOf (pre.map (fun a => colr K col a.1)) with hSdef
    have hpre := mask_bits K (pre.map (fun a => colr K col a.1))
      (by rw [List.map_append] at h3; exact h3.sublist (List.sublist_append_left _ _))
      (by intro x hx; obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hx; exact h4 b (by simp [hb]))
    have hcn : c ∉ pre.map (fun a => colr K col a.1) := by
      intro h; rw [List.map_append, List.nodup_append] at h3; exact h3.2.2 c h c (by simp [hcdef]) rfl
    have hSc : S.testBit c = false := by
      have := (hpre.2 c).not.2 hcn; simpa using this
    set S' := S ^^^ 2 ^ c with hS'def
    have hS'c : S'.testBit c = true := by rw [testBit_xor_two_pow, if_pos rfl, hSc]; rfl
    have hback : S' ^^^ 2 ^ c = S := by rw [hS'def, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
    have hlt : S < S' := by have := xor_two_pow_lt hS'c; rwa [hback] at this
    have hS'0 : S' ≠ 0 := by omega
    have H : st.1 ≤ a.2.1 ∧ (st.1 = a.2.1 → (st.2.1 : ℝ) ≤ a.2.2) := by
      rcases hp : pre.getLast? with _ | b
      · have : pre = [] := List.getLast?_eq_none_iff.1 hp
        rw [hnil this]
        refine ⟨Nat.zero_le _, fun _ => ?_⟩
        simp only [Nat.cast_zero]
        exact le_trans (Nat.cast_nonneg _) ha2
      · obtain ⟨hb1, hb2⟩ := hlast b hp
        have hbmem : b ∈ pre := List.mem_of_getLast? hp
        have hpw := (List.pairwise_append.1 h2).2.2 b hbmem a (by simp)
        refine ⟨le_trans hb1 hpw.1, fun hi => ?_⟩
        have hmu : b.2.1 = a.2.1 := le_antisymm hpw.1 (hi ▸ hb1)
        exact le_trans (hb2 (by omega)) (hpw.2 hmu)
    obtain ⟨st'', hext, hlex, hfin⟩ := ext_chain L st a ha1 ha2 ha3 H
    have hinvS : EntryInv L K col S st := E_sound L K col S st hst
    have hinv'' : EntryInv L K col S' st'' := by
      refine ext_inv L K col (S := S') (j := a.1) ?_ ha0 (h4 a (by simp)) hS'c hext
      rw [← hcdef, hback]; exact hinvS
    have hok'' : okSt L st'' = true := by
      unfold okSt
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨⟨feasB_of_inv L K col hinv'', hinv''.2.2.2.1⟩, le_trans hfin (job_le_capOf L a.1 ha0)⟩
    have hcand : candAt L K col (tabF L K col S') S' a.1 = some st'' := by
      unfold candAt
      rw [← hcdef, if_pos ⟨h4 a (by simp), hS'c⟩, hback, tabF_getD, if_pos hlt, hst]
      simp [hext, hok'']
    obtain ⟨-, h2f, -⟩ := pick_fold (candAt L K col (tabF L K col S') S') (List.range L.2.length) none
    obtain ⟨r, hr, hrl⟩ := h2f a.1 (List.mem_range.2 ha0) st'' hcand
    refine ⟨r, ?_, by simp, ?_⟩
    · rw [List.map_append, List.map_singleton, maskOf_snoc, ← hSdef, ← hcdef, ← hS'def]
      unfold E valAt
      rw [if_neg hS'0]; exact hr
    · intro a' ha'
      simp at ha'; subst ha'
      obtain ⟨hl1, hl2⟩ := hlex
      unfold lexLe at hrl
      refine ⟨by omega, fun hi => ?_⟩
      have h1' : r.1 = st''.1 := by omega
      have h2' : r.2.1 ≤ st''.2.1 := by omega
      have : (r.2.1 : ℝ) ≤ st''.2.1 := by exact_mod_cast h2'
      exact le_trans this (hl2 (by omega))
theorem solveRep_ge (hm : 0 < L.1) (ch : List (ℕ × ℕ × ℝ)) (hok : ChainOK L K col ch)
    (N : ℕ) (hN : 2 ^ K ≤ N) :
    ch.length ≤ (solveRep L K col N).length := by
  obtain ⟨st, hst, -, -⟩ := chain_complete L K col hm ch hok
  set cs := ch.map (fun a => colr K col a.1)
  have hb := mask_bits K cs hok.2.2.1 (by intro x hx; obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hx; exact hok.2.2.2 b hb)
  have hinv := E_sound L K col _ st hst
  have hperm : (st.2.2.map (fun t => colr K col t.1)).Perm cs := by
    rw [List.perm_ext_iff_of_nodup hinv.1 hok.2.2.1]
    intro c
    rw [hinv.2.1 c, hb.2 c]
    constructor
    · exact fun h => h.2
    · intro h; refine ⟨?_, h⟩
      obtain ⟨b, hb', rfl⟩ := List.mem_map.1 h; exact hok.2.2.2 b hb'
  have hlen : st.2.2.length = ch.length := by
    have := hperm.length_eq; simpa [cs] using this
  have hf := feasB_of_inv L K col hinv
  have hlt : maskOf cs < N := lt_of_lt_of_le hb.1 hN
  have hmem : E L K col (maskOf cs) ∈ tabF L K col N := by
    have hl : maskOf cs < (tabF L K col N).length := by rw [tabF_length]; exact hlt
    have := tabF_getD L K col N (maskOf cs)
    rw [if_pos hlt, List.getD_eq_getElem _ _ hl] at this
    rw [← this]; exact List.getElem_mem hl
  have := (fold_better_gen L schOf (tabF L K col N) [] (feasB_nil' L)).2.2 _ hmem
  rw [hst] at this
  simp only [schOf, Option.elim] at this
  rw [clean_eq L _ hf, hlen] at this
  exact this
end CoordBoundaries.Throughput.CC
end


