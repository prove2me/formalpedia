-- Prove2me | solution 1 for Zhang2026SptLpt.thm4
-- status  : ACCEPTED   (prove)
-- author  : @ichxorya
-- created : 2026-12-16T17:34:01.115072+00:00
-- url     : https://prove2.me/submissions/6590141b-34b5-4800-8a56-3d0a028977e5

import Definitions.hex_1f.hex_8f.Def_Zhang2026SptLpt_Defs
import Mathlib

open Finset

namespace ZSL26T4

/-! ### Part 1: greedy water filling with unit jobs -/

section Greedy

variable {h : ℕ} (hne : (univ : Finset (Fin h)).Nonempty) (w : Fin h → ℝ)

/-- The machine minimising the completion time `(c k + 1) / w k` of one more unit job. -/
noncomputable def pick (c : Fin h → ℕ) : Fin h :=
  (exists_min_image univ (fun k => ((c k : ℝ) + 1) / w k) hne).choose

lemma pick_min (c : Fin h → ℕ) (k : Fin h) :
    ((c (pick hne w c) : ℝ) + 1) / w (pick hne w c) ≤ ((c k : ℝ) + 1) / w k :=
  (exists_min_image univ (fun k => ((c k : ℝ) + 1) / w k) hne).choose_spec.2 k (mem_univ k)

/-- Job counts after `j` greedy assignments. -/
noncomputable def cnt : ℕ → Fin h → ℕ
  | 0 => fun _ => 0
  | j + 1 => Function.update (cnt j) (pick hne w (cnt j)) (cnt j (pick hne w (cnt j)) + 1)

/-- The machine receiving unit job `j`. -/
noncomputable def mach (j : ℕ) : Fin h := pick hne w (cnt hne w j)

lemma cnt_succ_self (j : ℕ) : cnt hne w (j + 1) (mach hne w j) = cnt hne w j (mach hne w j) + 1 := by
  simp only [cnt, mach, Function.update_self]

lemma cnt_succ_ne (j : ℕ) {k : Fin h} (hk : k ≠ mach hne w j) :
    cnt hne w (j + 1) k = cnt hne w j k := by
  simp only [cnt]
  exact Function.update_of_ne hk _ _

lemma cnt_eq (j : ℕ) (k : Fin h) :
    cnt hne w j k = ((range j).filter (fun l => mach hne w l = k)).card := by
  induction j with
  | zero => simp [cnt]
  | succ j ih =>
    rw [range_add_one, filter_insert]
    by_cases hk : mach hne w j = k
    · subst hk
      rw [cnt_succ_self, if_pos rfl, card_insert_of_notMem (by simp), ih]
    · rw [cnt_succ_ne hne w j (Ne.symm hk), if_neg hk, ih]

lemma cnt_mono {j j' : ℕ} (hjj : j ≤ j') (k : Fin h) : cnt hne w j k ≤ cnt hne w j' k := by
  rw [cnt_eq, cnt_eq]
  exact card_le_card (filter_subset_filter _ (range_subset_range.2 hjj))

lemma sum_cnt (j : ℕ) : ∑ k, cnt hne w j k = j := by
  induction j with
  | zero => simp [cnt]
  | succ j ih =>
    rw [← add_sum_erase _ _ (mem_univ (mach hne w j)), cnt_succ_self,
      sum_congr rfl fun k hk => cnt_succ_ne hne w j (ne_of_mem_erase hk),
      add_right_comm, add_sum_erase _ _ (mem_univ _), ih]

variable {w}

lemma cnt_inv (hw : ∀ k, 0 < w k) (j : ℕ) (k k' : Fin h) :
    (cnt hne w j k : ℝ) / w k ≤ ((cnt hne w j k' : ℝ) + 1) / w k' := by
  induction j generalizing k k' with
  | zero =>
    simp only [cnt, Nat.cast_zero, zero_div, zero_add]
    exact (div_pos one_pos (hw k')).le
  | succ j ih =>
    have hk' : ((cnt hne w j k' : ℝ) + 1) / w k' ≤ ((cnt hne w (j + 1) k' : ℝ) + 1) / w k' := by
      gcongr
      · exact (hw k').le
      · exact_mod_cast cnt_mono hne w (Nat.le_succ j) k'
    by_cases hk : k = mach hne w j
    · subst hk
      rw [cnt_succ_self]
      push_cast
      exact (pick_min hne w _ k').trans hk'
    · rw [cnt_succ_ne hne w j hk]
      exact (ih k k').trans hk'

/-- Final balance: after `⌊(∑ w) A⌋₊` unit jobs every machine's time lies in
`(A - 2 / w₀, A + 1 / w₀]`. -/
lemma cnt_bounds (hw : ∀ k, 0 < w k) {w0 : ℝ} (hw0 : 0 < w0) (hw0k : ∀ k, w0 ≤ w k)
    {A : ℝ} (hA : 0 ≤ A) (k : Fin h) :
    (cnt hne w ⌊(∑ k, w k) * A⌋₊ k : ℝ) / w k ≤ A + 1 / w0 ∧
      A - 2 / w0 < (cnt hne w ⌊(∑ k, w k) * A⌋₊ k : ℝ) / w k := by
  set N := ⌊(∑ k, w k) * A⌋₊ with hN
  have hX : 0 ≤ (∑ k, w k) * A := mul_nonneg (sum_nonneg fun k _ => (hw k).le) hA
  have hfl : (N : ℝ) ≤ (∑ k, w k) * A := Nat.floor_le hX
  have hfl' : (∑ k, w k) * A < N + 1 := Nat.lt_floor_add_one _
  have hsum : (∑ k, (cnt hne w N k : ℝ)) = N := by exact_mod_cast sum_cnt hne w N
  have hinv := cnt_inv hne hw N
  constructor
  · by_contra hcon
    push Not at hcon
    have hlt : ∀ k' ∈ (univ : Finset (Fin h)), w k' * A < (cnt hne w N k' : ℝ) := by
      intro k' _
      have h1 := (hcon.trans_le (hinv k k'))
      rw [lt_div_iff₀ (hw k')] at h1
      have h2 : w k' * (1 / w0) ≥ 1 := by
        rw [ge_iff_le, mul_one_div, le_div_iff₀ hw0, one_mul]; exact hw0k k'
      nlinarith
    have := sum_lt_sum_of_nonempty hne hlt
    rw [hsum, ← sum_mul] at this
    linarith
  · by_contra hcon
    push Not at hcon
    have hle : ∀ k' ∈ (univ : Finset (Fin h)), (cnt hne w N k' : ℝ) ≤ w k' * A - 1 := by
      intro k' _
      have h1 := (hinv k' k).trans (b := ((cnt hne w N k : ℝ) + 1) / w k) le_rfl
      have h3 : ((cnt hne w N k : ℝ) + 1) / w k ≤ A - 1 / w0 := by
        rw [add_div, one_div]
        have : (w k)⁻¹ ≤ 1 / w0 := by
          rw [one_div]; exact inv_anti₀ hw0 (hw0k k)
        have e2 : 2 / w0 = 2 * (1 / w0) := by ring
        linarith
      have h4 := h1.trans h3
      rw [div_le_iff₀ (hw k')] at h4
      have h2 : (A - 1 / w0) * w k' ≤ w k' * A - 1 := by
        have : w k' * (1 / w0) ≥ 1 := by
          rw [ge_iff_le, mul_one_div, le_div_iff₀ hw0, one_mul]; exact hw0k k'
        nlinarith
      linarith
    have := sum_le_sum hle
    rw [hsum, sum_sub_distrib, ← sum_mul] at this
    have hcard : (1 : ℝ) ≤ ∑ _k : Fin h, (1 : ℝ) := by
      rw [sum_const, card_univ, nsmul_eq_mul, mul_one]
      exact_mod_cast Fintype.card_pos_iff.2 ⟨hne.choose⟩
    linarith

end Greedy


/-! ### Part 2: allocation with capacities, `before` over ranges -/

lemma exists_alloc {m N : ℕ} (cap : Fin m → ℕ) (hN : N ≤ ∑ i, cap i) :
    ∃ f : Fin N → Fin m, ∀ i, (univ.filter (fun t => f t = i)).card ≤ cap i := by
  let e := (finSigmaFinEquiv (n := cap)).symm
  refine ⟨fun t => (e (Fin.castLE hN t)).1, fun i => ?_⟩
  have hT : ((Finset.univ : Finset (Fin (cap i))).map (Function.Embedding.sigmaMk (β := fun i => Fin (cap i)) i)).card
      = cap i := by rw [card_map, card_univ, Fintype.card_fin]
  rw [← hT]
  apply card_le_card_of_injOn (fun t => e (Fin.castLE hN t))
  · intro t ht
    have ht' : (e (Fin.castLE hN t)).1 = i := (mem_filter.1 ht).2
    rw [Finset.mem_coe, mem_map]
    dsimp only
    revert ht'
    generalize e (Fin.castLE hN t) = x
    obtain ⟨i', a⟩ := x
    rintro rfl
    exact ⟨a, mem_univ _, rfl⟩
  · intro t _ t' _ htt
    exact Fin.castLE_injective hN (e.injective htt)

/-- Priority of job `l` over job `l'` on machine `i`, for jobs indexed by naturals. -/
def precN (pN : ℕ → ℝ) (h : ℕ) {m : ℕ} (i : Fin m) (l l' : ℕ) : Prop :=
  if (i : ℕ) < h then pN l < pN l' ∨ (pN l = pN l' ∧ l < l')
  else pN l' < pN l ∨ (pN l = pN l' ∧ l < l')

open Classical in
lemma before_eq_range {n m : ℕ} (pN : ℕ → ℝ) (σN : ℕ → Fin m) (h : ℕ) (i : Fin m) (j : Fin n) :
    Zhang2026SptLpt.before (fun k : Fin n => pN k) h (fun k => σN k) i j =
      ∑ l ∈ range n, if σN l = i ∧ l ≠ j.val ∧ precN pN h i l j.val then pN l else 0 := by
  unfold Zhang2026SptLpt.before
  rw [sum_filter, ← Fin.sum_univ_eq_sum_range
    (fun l => if σN l = i ∧ l ≠ j.val ∧ precN pN h i l j.val then pN l else 0)]
  refine sum_congr rfl fun k _ => ?_
  have e : (σN k = i ∧ k ≠ j ∧ Zhang2026SptLpt.prec (fun k : Fin n => pN k) h i k j) ↔
      (σN k = i ∧ (k : ℕ) ≠ j.val ∧ precN pN h i k j.val) := by
    unfold Zhang2026SptLpt.prec precN
    rw [Fin.val_ne_iff, Fin.lt_def]
  by_cases hc : σN k = i ∧ (k : ℕ) ≠ j.val ∧ precN pN h i k j.val
  · rw [if_pos (e.2 hc), if_pos hc]
  · rw [if_neg (fun h' => hc (e.1 h')), if_neg hc]


/-! ### Part 3: `before` in the construction (abstract job data) -/

section Before

open Classical

variable {n m h N : ℕ} (pN : ℕ → ℝ) (σN : ℕ → Fin m)

lemma before_nonneg (hp : ∀ l, 0 ≤ pN l) (i : Fin m) (j : Fin n) :
    0 ≤ Zhang2026SptLpt.before (fun k : Fin n => pN k) h (fun k => σN k) i j := by
  rw [before_eq_range]
  exact sum_nonneg fun l _ => by split_ifs <;> simp [hp l]

lemma before_ge (hp : ∀ l, 0 ≤ pN l) (i : Fin m) (j : Fin n) {l : ℕ} (hl : l < n)
    (hσ : σN l = i) (hlj : l ≠ j.val) (hpr : precN pN h i l j.val) :
    pN l ≤ Zhang2026SptLpt.before (fun k : Fin n => pN k) h (fun k => σN k) i j := by
  rw [before_eq_range]
  have := single_le_sum (f := fun l => if σN l = i ∧ l ≠ j.val ∧ precN pN h i l j.val
    then pN l else 0) (fun l _ => by split_ifs <;> simp [hp l]) (mem_range.2 hl)
  simpa [hσ, hlj, hpr] using this

lemma before_zero (i : Fin m) (j : Fin n) (hσ : ∀ l < n, l ≠ j.val → σN l ≠ i) :
    Zhang2026SptLpt.before (fun k : Fin n => pN k) h (fun k => σN k) i j = 0 := by
  rw [before_eq_range]
  refine sum_eq_zero fun l hl => ?_
  rw [if_neg]
  rintro ⟨h1, h2, _⟩
  exact hσ l (mem_range.1 hl) h2 h1

variable {δ : ℝ} (g : ℕ → Fin h) (hhm : h ≤ m)

/-- `before` for a small job at an SPT machine. -/
lemma before_small (hNn : N ≤ n) (hps : ∀ l < N, pN l = δ) (hpb : ∀ l, N ≤ l → δ < pN l)
    (hσs : ∀ l < N, σN l = Fin.castLE hhm (g l)) (j : Fin n) (hj : j.val < N) (k : Fin h) :
    Zhang2026SptLpt.before (fun k : Fin n => pN k) h (fun k => σN k) (Fin.castLE hhm k) j =
      δ * ((range j.val).filter (fun l => g l = k)).card := by
  rw [before_eq_range]
  have hk : ((Fin.castLE hhm k : Fin m) : ℕ) < h := by simp
  have hterm : ∀ l ∈ range n, (if σN l = Fin.castLE hhm k ∧ l ≠ j.val ∧
      precN pN h (Fin.castLE hhm k) l j.val then pN l else 0) =
      if l < j.val ∧ g l = k then δ else 0 := by
    intro l hl
    unfold precN
    rw [if_pos hk, hps j hj]
    by_cases hlN : l < N
    · rw [hσs l hlN, hps l hlN]
      have hinj : Fin.castLE hhm (g l) = Fin.castLE hhm k ↔ g l = k :=
        (Fin.castLE_injective hhm).eq_iff
      split_ifs with h1 h2 h2
      · rfl
      · exfalso
        obtain ⟨h1a, h1b, h1c | ⟨_, h1c⟩⟩ := h1
        · exact lt_irrefl _ h1c
        · exact h2 ⟨h1c, hinj.1 h1a⟩
      · exfalso
        exact h1 ⟨hinj.2 h2.2, by omega, Or.inr ⟨rfl, h2.1⟩⟩
      · rfl
    · have hb := hpb l (not_lt.1 hlN)
      rw [if_neg (by rintro ⟨_, _, h3 | ⟨h3, _⟩⟩ <;> linarith), if_neg]
      omega
  rw [sum_congr rfl hterm, ← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
  congr 2
  apply congrArg
  ext l
  simp only [mem_filter, mem_range]
  omega

/-- `before` for the critical big job `N` at an SPT machine. -/
lemma before_crit (hNn : N < n) (hps : ∀ l < N, pN l = δ) (hpb : ∀ l, N ≤ l → δ < pN l)
    (hσs : ∀ l < N, σN l = Fin.castLE hhm (g l))
    (hσb : ∀ l, N < l → l < n → h ≤ (σN l : ℕ)) (k : Fin h) :
    Zhang2026SptLpt.before (fun k : Fin n => pN k) h (fun k => σN k) (Fin.castLE hhm k)
        ⟨N, hNn⟩ = δ * ((range N).filter (fun l => g l = k)).card := by
  rw [before_eq_range]
  have hk : ((Fin.castLE hhm k : Fin m) : ℕ) < h := by simp
  have hterm : ∀ l ∈ range n, (if σN l = Fin.castLE hhm k ∧ l ≠ N ∧
      precN pN h (Fin.castLE hhm k) l N then pN l else 0) =
      if l < N ∧ g l = k then δ else 0 := by
    intro l hl
    unfold precN
    rw [if_pos hk]
    have hbN := hpb N le_rfl
    by_cases hlN : l < N
    · rw [hσs l hlN, hps l hlN]
      have hinj : Fin.castLE hhm (g l) = Fin.castLE hhm k ↔ g l = k :=
        (Fin.castLE_injective hhm).eq_iff
      split_ifs with h1 h2 h2
      · rfl
      · exfalso
        exact h2 ⟨hlN, hinj.1 h1.1⟩
      · exfalso
        exact h1 ⟨hinj.2 h2.2, by omega, Or.inl hbN⟩
      · rfl
    · rw [if_neg, if_neg]
      · omega
      · rintro ⟨h1, h2, _⟩
        have hlt : N < l := by omega
        have := hσb l hlt (mem_range.1 hl)
        rw [h1] at this
        exact absurd hk (not_lt.2 this)
  rw [sum_congr rfl hterm, ← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
  congr 2
  apply congrArg
  ext l
  simp only [mem_filter, mem_range]
  omega

end Before


/-! ### Part 4: the instance -/

section Inst

/-- Machine of big job `t`: `h - 1 + t` (capped at `m - 1`). -/
def bigM (m h : ℕ) (hm : 0 < m) (t : ℕ) : Fin m := ⟨min (h - 1 + t) (m - 1), by omega⟩

lemma bigM_val (m h : ℕ) (hm : 0 < m) (t : ℕ) : (bigM m h hm t : ℕ) = min (h - 1 + t) (m - 1) := rfl

lemma bigM_of {m h : ℕ} (hm : 0 < m) (i : Fin m) (hi : h - 1 ≤ (i : ℕ)) :
    bigM m h hm ((i : ℕ) - (h - 1)) = i := by
  apply Fin.ext; rw [bigM_val]; omega

/-- Sizes of the big jobs: `p` on machine `h - 1`, blocking sizes on the LPT machines. -/
noncomputable def Bsz {m : ℕ} (h : ℕ) (s : Fin m → ℝ) (R pc ε : ℝ) (i : Fin m) : ℝ :=
  if (i : ℕ) = h - 1 then pc else max pc (s i * R - pc) + ε * s i

noncomputable def pN {m : ℕ} (h : ℕ) (hm : 0 < m) (s : Fin m → ℝ) (R pc ε δ : ℝ) (N l : ℕ) : ℝ :=
  if l < N then δ else Bsz h s R pc ε (bigM m h hm (l - N))

def σN {m h : ℕ} (hhm : h ≤ m) (hm : 0 < m) (g : ℕ → Fin h) (N l : ℕ) : Fin m :=
  if l < N then Fin.castLE hhm (g l) else bigM m h hm (l - N)

end Inst


/-! ### Part 5: the construction -/

set_option maxHeartbeats 4000000 in
open Zhang2026SptLpt in
theorem construction {m h : ℕ} (s : Fin m → ℝ) (hh : 1 ≤ h) (hhm : h < m) (hs : ∀ i, 0 < s i)
    (hmono : StrictMono s) {R pc : ℝ} {b : Fin m → ℝ} (hR : 1 < R)
    (hcap : (∑ i ∈ univ.filter (fun i : Fin m => (i : ℕ) < h), s i) *
        (R - pc / s ⟨h - 1, by omega⟩) + pc
        + ∑ i ∈ univ.filter (fun i : Fin m => h ≤ (i : ℕ)), b i ≤ ∑ i, s i)
    (hb : ∀ i : Fin m, h ≤ (i : ℕ) → pc ≤ b i ∧ s i * R - pc ≤ b i ∧ b i ≤ s i)
    (hph : pc ≤ s ⟨h - 1, by omega⟩)
    {δ ε η : ℝ} (hδ : 0 < δ) (hδp : δ < pc)
    (hgap : ∀ k : Fin m, (k : ℕ) < h - 1 →
      3 * δ / s ⟨0, by omega⟩ ≤ pc / s k - pc / s ⟨h - 1, by omega⟩)
    (hε : δ / s ⟨0, by omega⟩ ≤ ε) (hεη : ε ≤ η)
    (hmδ : (m : ℝ) * δ ≤ (∑ i, s i) * (η - ε)) :
    ∃ (n : ℕ) (p : Fin n → ℝ), (∀ j, 0 < p j) ∧ ∃ σ : Fin n → Fin m, IsNE p s h σ ∧
      R - 2 * δ / s ⟨0, by omega⟩ < makespan p s h σ ∧ optMakespan p s ≤ 1 + η := by
  have hm : 0 < m := by omega
  have hs0 : 0 < s ⟨0, hm⟩ := hs _
  have hs0le : ∀ i, s ⟨0, hm⟩ ≤ s i := fun i => hmono.monotone (Fin.le_def.2 (Nat.zero_le _))
  have hne : (univ : Finset (Fin h)).Nonempty := ⟨⟨0, hh⟩, mem_univ _⟩
  set w : Fin h → ℝ := fun k => s (Fin.castLE hhm.le k) with hw
  have hwpos : ∀ k, 0 < w k := fun k => hs _
  have hw0 : ∀ k, s ⟨0, hm⟩ ≤ w k := fun k => hs0le _
  have hpc : 0 < pc := by
    obtain ⟨_, h2, h3⟩ := hb ⟨h, hhm⟩ le_rfl
    have := hs ⟨h, hhm⟩
    nlinarith
  have hεpos : 0 < ε := lt_of_lt_of_le (div_pos hδ hs0) hε
  have hsih : 0 < s ⟨h - 1, by omega⟩ := hs _
  set T := R - pc / s ⟨h - 1, by omega⟩ with hT
  have hTpos : 0 < T := by
    have : pc / s ⟨h - 1, by omega⟩ ≤ 1 := (div_le_one hsih).2 hph
    linarith
  set A := T / δ with hA
  have hA0 : 0 ≤ A := (div_pos hTpos hδ).le
  set N := ⌊(∑ k, w k) * A⌋₊ with hN
  set g := mach hne w with hg
  set M := m - h + 1 with hM
  set n := N + M with hn
  set P := pN h hm s R pc ε δ N with hP
  set sg := σN hhm.le hm g N with hsg
  -- basic facts
  have hPs : ∀ l < N, P l = δ := fun l hl => if_pos hl
  have hPb : ∀ l, N ≤ l → P l = Bsz h s R pc ε (bigM m h hm (l - N)) :=
    fun l hl => if_neg (not_lt.2 hl)
  have hSs : ∀ l < N, sg l = Fin.castLE hhm.le (g l) := fun l hl => if_pos hl
  have hSb : ∀ l, N ≤ l → sg l = bigM m h hm (l - N) := fun l hl => if_neg (not_lt.2 hl)
  have hBih : ∀ i : Fin m, (i : ℕ) = h - 1 → Bsz h s R pc ε i = pc := fun i hi => if_pos hi
  have hBL : ∀ i : Fin m, h ≤ (i : ℕ) → Bsz h s R pc ε i = max pc (s i * R - pc) + ε * s i :=
    fun i hi => if_neg (by omega)
  have hBge : ∀ i, pc ≤ Bsz h s R pc ε i := by
    intro i; unfold Bsz; split_ifs
    · exact le_rfl
    · have := hs i
      have := le_max_left pc (s i * R - pc)
      nlinarith
  have hPbig : ∀ l, N ≤ l → δ < P l := fun l hl => by
    rw [hPb l hl]; exact lt_of_lt_of_le hδp (hBge _)
  have hPpos : ∀ l, 0 < P l := by
    intro l
    by_cases hl : l < N
    · rw [hPs l hl]; exact hδ
    · exact lt_trans hδ (hPbig l (not_lt.1 hl))
  have hPnn : ∀ l, 0 ≤ P l := fun l => (hPpos l).le
  have hbigval : ∀ t < M, (bigM m h hm t : ℕ) = h - 1 + t := by
    intro t ht; rw [bigM_val]; omega
  -- the big job of a machine `i ≥ h - 1`
  have hli : ∀ i : Fin m, h - 1 ≤ (i : ℕ) →
      N + ((i : ℕ) - (h - 1)) < n ∧ sg (N + ((i : ℕ) - (h - 1))) = i ∧
        P (N + ((i : ℕ) - (h - 1))) = Bsz h s R pc ε i := by
    intro i hi
    have hiN : N ≤ N + ((i : ℕ) - (h - 1)) := Nat.le_add_right _ _
    refine ⟨by omega, ?_, ?_⟩
    · rw [hSb _ hiN, Nat.add_sub_cancel_left, bigM_of hm i hi]
    · rw [hPb _ hiN, Nat.add_sub_cancel_left, bigM_of hm i hi]
  have hSbig : ∀ l, N < l → l < n → h ≤ (sg l : ℕ) := by
    intro l hl1 hl2
    rw [hSb l hl1.le, hbigval _ (by omega)]
    omega
  -- greedy bounds
  have htime : ∀ k, δ * (cnt hne w N k : ℝ) / w k ≤ T + δ / s ⟨0, hm⟩ ∧
      T - 2 * δ / s ⟨0, hm⟩ < δ * (cnt hne w N k : ℝ) / w k := by
    intro k
    obtain ⟨h1, h2⟩ := cnt_bounds hne hwpos hs0 hw0 hA0 k
    have e1 : δ * (cnt hne w N k : ℝ) / w k = δ * ((cnt hne w N k : ℝ) / w k) := mul_div_assoc _ _ _
    have e2 : δ * A = T := by rw [hA]; field_simp
    rw [e1]
    constructor
    · calc δ * ((cnt hne w N k : ℝ) / w k) ≤ δ * (A + 1 / s ⟨0, hm⟩) :=
            mul_le_mul_of_nonneg_left h1 hδ.le
        _ = T + δ / s ⟨0, hm⟩ := by rw [mul_add, e2]; ring
    · calc T - 2 * δ / s ⟨0, hm⟩ = δ * (A - 2 / s ⟨0, hm⟩) := by rw [mul_sub, e2]; ring
        _ < δ * ((cnt hne w N k : ℝ) / w k) := mul_lt_mul_of_pos_left h2 hδ
  have hcntN : ∀ j < N, ∀ k, (cnt hne w j k : ℝ) ≤ cnt hne w N k := fun j hj k => by
    exact_mod_cast cnt_mono hne w hj.le k
  have hNn : N < n := by omega
  have hwg : ∀ k, w k = s (Fin.castLE hhm.le k) := fun k => rfl
  have hsihle : ∀ i : Fin m, h ≤ (i : ℕ) → s ⟨h - 1, by omega⟩ ≤ s i := fun i hi =>
    hmono.monotone (Fin.le_def.2 (by simp only; omega))
  -- compl of the critical job
  have hcritc : ∀ c : ℝ, c = (cnt hne w N ⟨h - 1, by omega⟩ : ℝ) →
      (pc + δ * c) / s ⟨h - 1, by omega⟩ ≤ R + δ / s ⟨0, hm⟩ ∧
        R - 2 * δ / s ⟨0, hm⟩ < (pc + δ * c) / s ⟨h - 1, by omega⟩ := by
    intro c hc
    obtain ⟨h1, h2⟩ := htime ⟨h - 1, by omega⟩
    rw [← hc] at h1 h2
    have e : (pc + δ * c) / s ⟨h - 1, by omega⟩ = pc / s ⟨h - 1, by omega⟩ + δ * c / w ⟨h - 1, by omega⟩ := by
      rw [add_div]; rfl
    rw [e]
    constructor <;> linarith
  refine ⟨n, fun j => P j, fun j => hPpos j, fun j => sg j, ?_, ?_, ?_⟩
  · -- Nash equilibrium
    intro j i
    unfold Zhang2026SptLpt.compl
    beta_reduce
    have hBef := before_nonneg (n := n) (h := h) P sg hPnn
    by_cases hjN : (j : ℕ) < N
    · -- a small job
      have hown : before (fun k : Fin n => P k) h (fun k => sg k) (sg j) j
          = δ * (cnt hne w j (g j) : ℝ) := by
        rw [hSs j hjN, before_small P sg g hhm.le hNn.le hPs hPbig hSs j hjN, cnt_eq]
      rw [hown, hPs j hjN, hSs j hjN]
      have hcomp : (δ + δ * (cnt hne w j (g j) : ℝ)) / s (Fin.castLE hhm.le (g j))
          = δ * ((cnt hne w j (g j) : ℝ) + 1) / w (g j) := by rw [hwg]; ring
      rw [hcomp]
      by_cases hi : (i : ℕ) < h
      · have hik : i = Fin.castLE hhm.le ⟨i, hi⟩ := Fin.ext rfl
        rw [hik, before_small P sg g hhm.le hNn.le hPs hPbig hSs j hjN, ← cnt_eq]
        have hpm := pick_min hne w (cnt hne w j) ⟨i, hi⟩
        have e1 : δ + δ * (cnt hne w j ⟨i, hi⟩ : ℝ) = δ * ((cnt hne w j ⟨i, hi⟩ : ℝ) + 1) := by ring
        rw [e1, mul_div_assoc, mul_div_assoc, ← hwg]
        exact mul_le_mul_of_nonneg_left hpm hδ.le
      · have hih : h ≤ (i : ℕ) := not_lt.1 hi
        obtain ⟨hl1, hl2, hl3⟩ := hli i (by omega)
        have hge : Bsz h s R pc ε i ≤ before (fun k : Fin n => P k) h (fun k => sg k) i j := by
          rw [← hl3]
          apply before_ge P sg hPnn i j hl1 hl2 (by omega)
          unfold precN; rw [if_neg hi, hl3, hPs j hjN]
          exact Or.inl (lt_of_lt_of_le hδp (hBge i))
        have hc1 : δ * ((cnt hne w j (g j) : ℝ) + 1) / w (g j) ≤ T + δ / s ⟨0, hm⟩ := by
          have hsucc : ((cnt hne w j (g j) : ℝ) + 1) ≤ cnt hne w N (g j) := by
            have h1 := cnt_succ_self hne w j
            have h2 := cnt_mono hne w (show (j : ℕ) + 1 ≤ N by omega) (mach hne w j)
            rw [h1] at h2
            exact_mod_cast h2
          calc δ * ((cnt hne w j (g j) : ℝ) + 1) / w (g j)
              ≤ δ * (cnt hne w N (g j) : ℝ) / w (g j) := by
                gcongr; exact (hwpos _).le
            _ ≤ _ := (htime _).1
        have hc2 : T + δ / s ⟨0, hm⟩ ≤ (δ + Bsz h s R pc ε i) / s i := by
          rw [hBL i hih]
          have hsi := hs i
          have h1 : pc / s i ≤ pc / s ⟨h - 1, by omega⟩ :=
            div_le_div_of_nonneg_left hpc.le hsih (hsihle i hih)
          rw [le_div_iff₀ hsi]
          have h3 : s i * R - pc ≤ max pc (s i * R - pc) := le_max_right _ _
          have h4 : pc / s i * s i = pc := div_mul_cancel₀ _ hsi.ne'
          have h5 : δ / s ⟨0, hm⟩ * s i ≤ ε * s i := mul_le_mul_of_nonneg_right hε hsi.le
          have h6 : pc / s ⟨h - 1, by omega⟩ * s i ≥ pc / s i * s i :=
            mul_le_mul_of_nonneg_right h1 hsi.le
          rw [hT]
          nlinarith
        calc _ ≤ T + δ / s ⟨0, hm⟩ := hc1
          _ ≤ (δ + Bsz h s R pc ε i) / s i := hc2
          _ ≤ (δ + before (fun k : Fin n => P k) h (fun k => sg k) i j) / s i := by
            gcongr; exact (hs i).le
    · have hjN' : N ≤ (j : ℕ) := not_lt.1 hjN
      by_cases hjc : (j : ℕ) = N
      · -- the critical job
        obtain rfl : j = ⟨N, hNn⟩ := Fin.ext hjc
        have hkh : (⟨h - 1, by omega⟩ : Fin m) = Fin.castLE hhm.le ⟨h - 1, by omega⟩ := Fin.ext rfl
        have hsj : sg N = Fin.castLE hhm.le ⟨h - 1, by omega⟩ := by
          rw [hSb _ le_rfl, Nat.sub_self]; apply Fin.ext; rw [bigM_val]; simp; omega
        have hPj : P N = pc := by
          rw [hPb _ le_rfl, Nat.sub_self]; apply hBih; rw [bigM_val]; omega
        have hcrit := fun k => before_crit P sg g hhm.le hNn hPs hPbig hSs hSbig k
        simp only at hsj hPj ⊢
        rw [hsj, hPj, hcrit, ← cnt_eq, ← hkh]
        obtain ⟨hc1, -⟩ := hcritc _ rfl
        by_cases hi : (i : ℕ) < h
        · have hik : i = Fin.castLE hhm.le ⟨i, hi⟩ := Fin.ext rfl
          rw [hik, hcrit, ← cnt_eq]
          by_cases hk : (i : ℕ) = h - 1
          · have : (⟨i, hi⟩ : Fin h) = ⟨h - 1, by omega⟩ := Fin.ext hk
            rw [this, ← hkh]
          · have hk' : (i : ℕ) < h - 1 := by omega
            have hg := hgap i hk'
            obtain ⟨-, ht2⟩ := htime ⟨i, hi⟩
            have e : (pc + δ * (cnt hne w N ⟨i, hi⟩ : ℝ)) / s (Fin.castLE hhm.le ⟨i, hi⟩)
                = pc / s i + δ * (cnt hne w N ⟨i, hi⟩ : ℝ) / w ⟨i, hi⟩ := by
              rw [add_div, ← hik]; rfl
            rw [e]
            have e2 : 3 * δ / s ⟨0, hm⟩ = 3 * (δ / s ⟨0, hm⟩) := by ring
            have e3 : 2 * δ / s ⟨0, hm⟩ = 2 * (δ / s ⟨0, hm⟩) := by ring
            rw [hT] at ht2
            linarith
        · have hih : h ≤ (i : ℕ) := not_lt.1 hi
          obtain ⟨hl1, hl2, hl3⟩ := hli i (by omega)
          have hge : Bsz h s R pc ε i ≤
              before (fun k : Fin n => P k) h (fun k => sg k) i ⟨N, hNn⟩ := by
            rw [← hl3]
            apply before_ge P sg hPnn i ⟨N, hNn⟩ hl1 hl2 (by simp only; omega)
            unfold precN; rw [if_neg hi, hl3]
            simp only
            rw [hPj]
            rw [hBL i hih]
            left
            have := le_max_left pc (s i * R - pc)
            have := hs i
            nlinarith
          have hsi := hs i
          calc _ ≤ R + δ / s ⟨0, hm⟩ := hc1
            _ ≤ R + ε := by linarith
            _ ≤ (pc + Bsz h s R pc ε i) / s i := by
              rw [hBL i hih, le_div_iff₀ hsi]
              have := le_max_right pc (s i * R - pc)
              have e : (R + ε) * s i = s i * R + ε * s i := by ring
              linarith
            _ ≤ _ := by gcongr
      · -- a blocking job on the LPT machine `ib`
        have hjt : (j : ℕ) - N < M := by omega
        have hjt1 : 1 ≤ (j : ℕ) - N := by omega
        set ib := bigM m h hm ((j : ℕ) - N) with hibdef
        have hibval : (ib : ℕ) = h - 1 + ((j : ℕ) - N) := hbigval _ hjt
        have hib : h ≤ (ib : ℕ) := by omega
        have hsj : sg j = ib := hSb _ hjN'
        have hPj : P j = Bsz h s R pc ε ib := hPb _ hjN'
        have hzero : before (fun k : Fin n => P k) h (fun k => sg k) ib j = 0 := by
          apply before_zero P sg ib j
          intro l hl hlj
          by_cases hlN : l < N
          · rw [hSs l hlN]
            intro he
            have := congrArg Fin.val he
            simp at this
            omega
          · rw [hSb l (not_lt.1 hlN)]
            intro he
            have := congrArg Fin.val he
            rw [hbigval _ (by omega), hibval] at this
            omega
        rw [hsj, hPj, hzero, add_zero]
        have hsib := hs ib
        have hcomp : Bsz h s R pc ε ib / s ib ≤ R + ε := by
          rw [hBL ib hib, div_le_iff₀ hsib]
          have h1 : pc ≤ s ib * R := by
            have := hsihle ib hib
            nlinarith
          have h2 : max pc (s ib * R - pc) ≤ s ib * R := max_le h1 (by linarith)
          nlinarith
        by_cases hii : (i : ℕ) ≤ (ib : ℕ)
        · have hsi := hs i
          have hle : s i ≤ s ib := hmono.monotone (Fin.le_def.2 hii)
          have hB0 : 0 ≤ Bsz h s R pc ε ib := le_trans hpc.le (hBge _)
          calc Bsz h s R pc ε ib / s ib ≤ Bsz h s R pc ε ib / s i :=
                div_le_div_of_nonneg_left hB0 hsi hle
            _ ≤ _ := by
              gcongr
              exact le_add_of_nonneg_right (hBef i j)
        · have hii' : (ib : ℕ) < (i : ℕ) := by omega
          have hih : h ≤ (i : ℕ) := by omega
          obtain ⟨hl1, hl2, hl3⟩ := hli i (by omega)
          have hlt : s ib < s i := hmono (Fin.lt_def.2 hii')
          have hBlt : Bsz h s R pc ε ib < Bsz h s R pc ε i := by
            rw [hBL ib hib, hBL i hih]
            have : max pc (s ib * R - pc) ≤ max pc (s i * R - pc) :=
              max_le_max le_rfl (by nlinarith)
            have : ε * s ib < ε * s i := mul_lt_mul_of_pos_left hlt hεpos
            linarith
          have hge : Bsz h s R pc ε i ≤ before (fun k : Fin n => P k) h (fun k => sg k) i j := by
            rw [← hl3]
            apply before_ge P sg hPnn i j hl1 hl2 (by intro he; rw [he] at hl2; rw [hsj] at hl2; exact absurd (congrArg Fin.val hl2) (by omega))
            unfold precN; rw [if_neg (by omega), hl3, hPj]
            exact Or.inl hBlt
          have hsi := hs i
          calc Bsz h s R pc ε ib / s ib ≤ R + ε := hcomp
            _ ≤ (pc + Bsz h s R pc ε i) / s i := by
              rw [hBL i hih, le_div_iff₀ hsi]
              have := le_max_right pc (s i * R - pc)
              have e : (R + ε) * s i = s i * R + ε * s i := by ring
              linarith
            _ ≤ (Bsz h s R pc ε ib + Bsz h s R pc ε i) / s i := by
              gcongr; exact hBge _
            _ ≤ _ := by gcongr
  · -- the makespan is at least the critical job's completion time
    obtain ⟨-, hc2⟩ := hcritc _ rfl
    have hkh : (⟨h - 1, by omega⟩ : Fin m) = Fin.castLE hhm.le ⟨h - 1, by omega⟩ := Fin.ext rfl
    have hsj : sg N = Fin.castLE hhm.le ⟨h - 1, by omega⟩ := by
      rw [hSb _ le_rfl, Nat.sub_self]; apply Fin.ext; rw [bigM_val]; simp; omega
    have hPj : P N = pc := by
      rw [hPb _ le_rfl, Nat.sub_self]; apply hBih; rw [bigM_val]; omega
    have hcompl : Zhang2026SptLpt.compl (fun j : Fin n => P j) s h (fun j => sg j) ⟨N, hNn⟩
        = (pc + δ * (cnt hne w N ⟨h - 1, by omega⟩ : ℝ)) / s ⟨h - 1, by omega⟩ := by
      unfold Zhang2026SptLpt.compl
      beta_reduce
      simp only
      rw [hsj, hPj, before_crit P sg g hhm.le hNn hPs hPbig hSs hSbig, ← cnt_eq, ← hkh]
    calc R - 2 * δ / s ⟨0, hm⟩ < _ := hc2
      _ = _ := hcompl.symm
      _ ≤ makespan (fun j : Fin n => P j) s h (fun j => sg j) :=
        le_ciSup (Finite.bddAbove_range _) (⟨N, hNn⟩ : Fin n)
  · -- an explicit centralised schedule of makespan at most `1 + η`
    set big : Fin m → ℝ := fun i => if h - 1 ≤ (i : ℕ) then Bsz h s R pc ε i else 0 with hbig
    set r : Fin m → ℝ := fun i => s i * (1 + η) - big i with hr
    have hr0 : ∀ i, 0 ≤ r i := by
      intro i
      simp only [hr, hbig]
      have hsi := hs i
      split_ifs with hi
      · by_cases hi' : (i : ℕ) = h - 1
        · rw [hBih i hi']
          have : s ⟨h - 1, by omega⟩ = s i := congrArg s (Fin.ext hi'.symm)
          have hη : 0 ≤ η := le_trans hεpos.le hεη
          nlinarith
        · have hih : h ≤ (i : ℕ) := by omega
          rw [hBL i hih]
          obtain ⟨h1, h2, h3⟩ := hb i hih
          have : max pc (s i * R - pc) ≤ b i := max_le h1 h2
          have : ε * s i ≤ η * s i := mul_le_mul_of_nonneg_right hεη hsi.le
          nlinarith
      · have hη : 0 ≤ η := le_trans hεpos.le hεη
        nlinarith
    set cap : Fin m → ℕ := fun i => ⌊r i / δ⌋₊ with hcapdef
    have hSH : ∑ k, w k = ∑ i ∈ univ.filter (fun i : Fin m => (i : ℕ) < h), s i := by
      have hmap : (univ : Finset (Fin h)).map (Fin.castLEEmb hhm.le) =
          univ.filter (fun i : Fin m => (i : ℕ) < h) := by
        ext i
        simp only [mem_map, mem_univ, true_and, mem_filter]
        constructor
        · rintro ⟨k, rfl⟩; simp
        · intro hi; exact ⟨⟨i, hi⟩, Fin.ext rfl⟩
      rw [← hmap, sum_map]
      rfl
    have hbigsum : ∑ i, big i ≤ pc + ∑ i ∈ univ.filter (fun i : Fin m => h ≤ (i : ℕ)), b i
        + ε * ∑ i, s i := by
      rw [← sum_filter_add_sum_filter_not univ (fun i : Fin m => h ≤ (i : ℕ))]
      have hA1 : ∑ i ∈ univ.filter (fun i : Fin m => h ≤ (i : ℕ)), big i ≤
          ∑ i ∈ univ.filter (fun i : Fin m => h ≤ (i : ℕ)), b i +
            ε * ∑ i ∈ univ.filter (fun i : Fin m => h ≤ (i : ℕ)), s i := by
        rw [mul_sum, ← sum_add_distrib]
        refine sum_le_sum fun i hi => ?_
        have hih := (mem_filter.1 hi).2
        simp only [hbig]
        rw [if_pos (by omega), hBL i hih]
        obtain ⟨h1, h2, _⟩ := hb i hih
        have := max_le h1 h2
        linarith
      have hA2 : ∑ i ∈ univ.filter (fun i : Fin m => ¬ h ≤ (i : ℕ)), big i = pc := by
        rw [sum_eq_single (⟨h - 1, by omega⟩ : Fin m)]
        · simp only [hbig]; rw [if_pos le_rfl, hBih _ rfl]
        · intro i hi hne'
          have hi' := (mem_filter.1 hi).2
          simp only [hbig]
          rw [if_neg]
          intro hle
          exact hne' (Fin.ext (by simp; omega))
        · intro hn'; exfalso; exact hn' (mem_filter.2 ⟨mem_univ _, by simp; omega⟩)
      have hA3 : ∑ i ∈ univ.filter (fun i : Fin m => h ≤ (i : ℕ)), s i ≤ ∑ i, s i :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun i _ _ => (hs i).le)
      have := mul_le_mul_of_nonneg_left hA3 hεpos.le
      linarith
    have hcapN : N ≤ ∑ i, cap i := by
      have h1 : (N : ℝ) ≤ (∑ k, w k) * A := Nat.floor_le (mul_nonneg (sum_nonneg fun k _ => (hwpos k).le) hA0)
      have h2 : ∀ i, r i / δ - 1 ≤ (cap i : ℝ) := fun i => by
        have := Nat.lt_floor_add_one (r i / δ); simp only [hcapdef]; linarith
      have h3 : ∑ i, (r i / δ - 1) ≤ ∑ i, (cap i : ℝ) := sum_le_sum fun i _ => h2 i
      have h4 : (∑ k, w k) * A ≤ ∑ i, (r i / δ - 1) := by
        rw [sum_sub_distrib, ← sum_div, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
          mul_one, le_sub_iff_add_le, le_div_iff₀ hδ, add_mul, hA]
        have e : (∑ k, w k) * (T / δ) * δ = (∑ k, w k) * T := by field_simp
        rw [e]
        have hrs : ∑ i, r i = (∑ i, s i) * (1 + η) - ∑ i, big i := by
          simp only [hr]; rw [sum_sub_distrib, sum_mul]
        rw [hrs, hSH]
        have := hcap
        nlinarith
      have : (N : ℝ) ≤ ((∑ i, cap i : ℕ) : ℝ) := by push_cast; linarith
      exact_mod_cast this
    obtain ⟨f, hf⟩ := exists_alloc cap hcapN
    set xN : ℕ → Fin m := fun l => if hl : l < N then f ⟨l, hl⟩ else bigM m h hm (l - N) with hxN
    have hload : ∀ i, ∑ k ∈ univ.filter (fun k : Fin n => xN k = i), P k ≤ s i * (1 + η) := by
      intro i
      rw [sum_filter, Fin.sum_univ_eq_sum_range (fun l => if xN l = i then P l else 0) n,
        hn, sum_range_add]
      have hfirst : ∑ l ∈ range N, (if xN l = i then P l else 0) ≤ r i := by
        rw [← Fin.sum_univ_eq_sum_range (fun l => if xN l = i then P l else 0) N]
        have : ∀ t : Fin N, (if xN t = i then P t else 0) = if f t = i then δ else 0 := by
          intro t
          have hx : xN t = f t := by simp only [hxN]; rw [dif_pos t.2]
          rw [hx, hPs t t.2]
        rw [sum_congr rfl fun t _ => this t, ← sum_filter, sum_const, nsmul_eq_mul]
        calc ((univ.filter (fun t => f t = i)).card : ℝ) * δ ≤ (cap i : ℝ) * δ := by
              gcongr; exact_mod_cast hf i
          _ ≤ r i := by
            simp only [hcapdef]
            have := Nat.floor_le (div_nonneg (hr0 i) hδ.le)
            calc (⌊r i / δ⌋₊ : ℝ) * δ ≤ r i / δ * δ := by gcongr
              _ = r i := div_mul_cancel₀ _ hδ.ne'
      have hsecond : ∑ t ∈ range M, (if xN (N + t) = i then P (N + t) else 0) = big i := by
        have hx : ∀ t, xN (N + t) = bigM m h hm t := fun t => by
          simp only [hxN]; rw [dif_neg (by omega), Nat.add_sub_cancel_left]
        have hp : ∀ t, P (N + t) = Bsz h s R pc ε (bigM m h hm t) := fun t => by
          rw [hPb _ (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
        simp only [hx, hp, hbig]
        by_cases hi : h - 1 ≤ (i : ℕ)
        · rw [if_pos hi, sum_eq_single ((i : ℕ) - (h - 1))]
          · rw [bigM_of hm i hi, if_pos rfl]
          · intro t ht hne'
            rw [if_neg]
            intro he
            have := congrArg Fin.val he
            rw [hbigval t (mem_range.1 ht)] at this
            omega
          · intro hn'; exfalso; exact hn' (mem_range.2 (by omega))
        · rw [if_neg hi]
          refine sum_eq_zero fun t ht => ?_
          rw [if_neg]
          intro he
          have := congrArg Fin.val he
          rw [hbigval t (mem_range.1 ht)] at this
          omega
      rw [hsecond]
      have : r i + big i = s i * (1 + η) := by simp only [hr]; ring
      linarith
    let x : (Fin n → Fin m) × Equiv.Perm (Fin n) := (fun j => xN j, Equiv.refl _)
    have hnn : ∀ (x' : (Fin n → Fin m) × Equiv.Perm (Fin n)) (j : Fin n),
        0 ≤ schedCompl (fun j : Fin n => P j) s x' j := fun x' j =>
      div_nonneg (sum_nonneg fun k _ => hPnn _) (hs _).le
    have hsched : ∀ j, schedCompl (fun j : Fin n => P j) s x j ≤ 1 + η := by
      intro j
      unfold schedCompl
      rw [div_le_iff₀ (hs _)]
      calc ∑ k ∈ univ.filter (fun k => x.1 k = x.1 j ∧ x.2 k ≤ x.2 j), P k
          ≤ ∑ k ∈ univ.filter (fun k : Fin n => xN k = xN j), P k := by
            apply sum_le_sum_of_subset_of_nonneg
            · intro k hk
              rw [mem_filter] at hk ⊢
              exact ⟨hk.1, hk.2.1⟩
            · intro k _ _; exact hPnn _
        _ ≤ s (xN j) * (1 + η) := hload _
        _ = (1 + η) * s (x.1 j) := by rw [mul_comm]
    haveI : Nonempty (Fin n) := ⟨⟨N, hNn⟩⟩
    calc optMakespan (fun j : Fin n => P j) s ≤ ⨆ j, schedCompl (fun j : Fin n => P j) s x j := by
          apply ciInf_le
          refine ⟨0, ?_⟩
          rintro _ ⟨x', rfl⟩
          exact le_ciSup_of_le (Finite.bddAbove_range _) ⟨N, hNn⟩ (hnn x' _)
      _ ≤ 1 + η := ciSup_le hsched


/-! ### Part 6: one job, and the final assembly -/

open Zhang2026SptLpt in
lemma opt_nonneg {n m : ℕ} (hm : 0 < m) (p : Fin n → ℝ) (hp : ∀ j, 0 < p j) (s : Fin m → ℝ)
    (hs : ∀ i, 0 < s i) : 0 ≤ optMakespan p s := by
  haveI : Nonempty ((Fin n → Fin m) × Equiv.Perm (Fin n)) := ⟨(fun _ => ⟨0, hm⟩, Equiv.refl _)⟩
  apply le_ciInf
  intro x
  apply Real.iSup_nonneg
  intro j
  exact div_nonneg (sum_nonneg fun k _ => (hp k).le) (hs _).le

open Zhang2026SptLpt in
lemma one_job {m : ℕ} (h : ℕ) (hm : 0 < m) (s : Fin m → ℝ) (hs : ∀ i, 0 < s i)
    (hmono : StrictMono s) :
    ∃ (p : Fin 1 → ℝ), (∀ j, 0 < p j) ∧ ∃ σ : Fin 1 → Fin m, IsNE p s h σ ∧
      makespan p s h σ = 1 / s ⟨m - 1, by omega⟩ ∧ optMakespan p s ≤ 1 / s ⟨m - 1, by omega⟩ := by
  have hb0 : ∀ i (j : Fin 1), before (fun _ : Fin 1 => (1 : ℝ)) h (fun _ => (⟨m - 1, by omega⟩ : Fin m)) i j = 0 := by
    intro i j
    unfold before
    apply sum_eq_zero
    intro k hk
    exfalso
    exact (mem_filter.1 hk).2.2.1 (Subsingleton.elim _ _)
  have hcompl : ∀ j : Fin 1, Zhang2026SptLpt.compl (fun _ : Fin 1 => (1 : ℝ)) s h (fun _ => (⟨m - 1, by omega⟩ : Fin m)) j
      = 1 / s ⟨m - 1, by omega⟩ := by
    intro j; unfold Zhang2026SptLpt.compl; rw [hb0, add_zero]
  refine ⟨fun _ => 1, fun _ => one_pos, fun _ => ⟨m - 1, by omega⟩, ?_, ?_, ?_⟩
  · intro j i
    rw [hcompl, hb0, add_zero]
    apply one_div_le_one_div_of_le (hs i)
    exact hmono.monotone (Fin.le_def.2 (by simp only; omega))
  · unfold makespan
    simp only [hcompl, ciSup_const]
  · apply ciInf_le_of_le ⟨0, ?_⟩ ((fun _ => ⟨m - 1, by omega⟩), Equiv.refl _)
    · apply ciSup_le
      intro j
      unfold schedCompl
      apply div_le_div_of_nonneg_right _ (hs _).le
      calc ∑ k ∈ univ.filter (fun k : Fin 1 => (⟨m - 1, by omega⟩ : Fin m) = ⟨m - 1, by omega⟩ ∧
            (Equiv.refl (Fin 1)) k ≤ (Equiv.refl (Fin 1)) j), (1 : ℝ)
          ≤ ∑ k : Fin 1, (1 : ℝ) := sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
            (fun _ _ _ => zero_le_one)
        _ = 1 := by simp
    · rintro _ ⟨x', rfl⟩
      exact Real.iSup_nonneg fun j => div_nonneg (sum_nonneg fun _ _ => zero_le_one) (hs _).le

open Zhang2026SptLpt in
theorem main (m h : ℕ) (s : Fin m → ℝ) (hh : 1 ≤ h) (hhm : h < m) (hs : ∀ i, 0 < s i)
    (hmono : StrictMono s) : LowerCmax s h (LF s h hh hhm) := by
  intro ε₀ hε₀
  have hm : 0 < m := by omega
  set S := {R : ℝ | ∃ (p : ℝ) (b : Fin m → ℝ),
    (∑ i ∈ univ.filter (fun i : Fin m => (i : ℕ) < h), s i) * (R - p / s ⟨h - 1, by omega⟩) + p
        + ∑ i ∈ univ.filter (fun i : Fin m => h ≤ (i : ℕ)), b i ≤ ∑ i, s i ∧
    (∀ i : Fin m, h ≤ (i : ℕ) → p ≤ b i ∧ s i * R - p ≤ b i ∧ b i ≤ s i) ∧
    0 ≤ p ∧ p ≤ s ⟨h - 1, by omega⟩ ∧ 1 ≤ R} with hS
  have hLF : LF s h hh hhm = sSup S := rfl
  have hsih : s ⟨h - 1, by omega⟩ ≤ s ⟨h, hhm⟩ := hmono.monotone (Fin.le_def.2 (by simp))
  have hne : S.Nonempty := by
    refine ⟨1, s ⟨h - 1, by omega⟩, s, ?_, ?_, (hs _).le, le_rfl, le_rfl⟩
    · rw [div_self (ne_of_gt (hs _)), sub_self, mul_zero, zero_add,
        ← sum_filter_add_sum_filter_not univ
        (fun i : Fin m => h ≤ (i : ℕ)) s]
      have : s ⟨h - 1, by omega⟩ ≤ ∑ i ∈ univ.filter (fun i : Fin m => ¬ h ≤ (i : ℕ)), s i :=
        single_le_sum (fun i _ => (hs i).le) (mem_filter.2 ⟨mem_univ _, by simp; omega⟩)
      linarith
    · intro i hi
      refine ⟨?_, by rw [mul_one]; linarith [hs ⟨h - 1, by omega⟩], le_rfl⟩
      exact hmono.monotone (Fin.le_def.2 (by simp only; omega))
  have hbdd : BddAbove S := by
    refine ⟨2, ?_⟩
    rintro R ⟨p, b, -, hb, -, hp, -⟩
    obtain ⟨-, h2, h3⟩ := hb ⟨h, hhm⟩ le_rfl
    have := hs ⟨h, hhm⟩
    nlinarith
  have hLF2 : LF s h hh hhm ≤ 2 := by
    rw [hLF]
    apply csSup_le hne
    rintro R ⟨p, b, -, hb, -, hp, -⟩
    obtain ⟨-, h2, h3⟩ := hb ⟨h, hhm⟩ le_rfl
    have := hs ⟨h, hhm⟩
    nlinarith
  obtain ⟨R, hRS, hRlt⟩ := exists_lt_of_lt_csSup hne (show LF s h hh hhm - ε₀ / 2 < sSup S by
    rw [← hLF]; linarith)
  obtain ⟨pc, b, hcap, hb, hp0, hph, hR1⟩ := hRS
  rcases eq_or_lt_of_le hR1 with hR | hR
  · -- `R = 1`: a single job suffices
    obtain ⟨p, hp, σ, hNE, hmk, hopt⟩ := one_job h hm s hs hmono
    refine ⟨1, p, hp, σ, hNE, ?_⟩
    have ho := opt_nonneg hm p hp s hs
    have hsm := hs ⟨m - 1, by omega⟩
    rw [hmk]
    by_cases hc : LF s h hh hhm - ε₀ ≤ 0
    · have := mul_nonpos_of_nonpos_of_nonneg hc ho
      have : 0 < 1 / s ⟨m - 1, by omega⟩ := by positivity
      linarith
    · push Not at hc
      calc (LF s h hh hhm - ε₀) * optMakespan p s ≤ (LF s h hh hhm - ε₀) * (1 / s ⟨m - 1, by omega⟩) :=
            mul_le_mul_of_nonneg_left hopt hc.le
        _ < 1 * (1 / s ⟨m - 1, by omega⟩) := by
            apply mul_lt_mul_of_pos_right _ (by positivity); linarith
        _ = _ := one_mul _
  · -- `R > 1`: the fluid construction
    have hs0 : 0 < s ⟨0, hm⟩ := hs _
    have hpc : 0 < pc := by
      obtain ⟨_, h2, h3⟩ := hb ⟨h, hhm⟩ le_rfl
      have := hs ⟨h, hhm⟩
      nlinarith
    set Stot := ∑ i, s i with hStot
    have hStot0 : 0 < Stot := sum_pos (fun i _ => hs i) ⟨⟨0, hm⟩, mem_univ _⟩
    set gap0 : ℝ := if hh2 : 2 ≤ h then pc / s ⟨h - 2, by omega⟩ - pc / s ⟨h - 1, by omega⟩
      else 1 with hgap0
    have hgap0pos : 0 < gap0 := by
      rw [hgap0]; split_ifs with hh2
      · have hlt : s ⟨h - 2, by omega⟩ < s ⟨h - 1, by omega⟩ := hmono (Fin.lt_def.2 (by simp; omega))
        have := div_lt_div_of_pos_left hpc (hs _) hlt
        linarith
      · exact one_pos
    have hgapk : ∀ k : Fin m, (k : ℕ) < h - 1 → gap0 ≤ pc / s k - pc / s ⟨h - 1, by omega⟩ := by
      intro k hk
      rw [hgap0, dif_pos (by omega)]
      have hle : s k ≤ s ⟨h - 2, by omega⟩ := hmono.monotone (Fin.le_def.2 (by simp; omega))
      have := div_le_div_of_nonneg_left hpc.le (hs k) hle
      linarith
    set η := ε₀ / 8 with hη
    set ε := ε₀ / 16 with hε
    set δ := min (min (min (pc / 2) (s ⟨0, hm⟩ * ε)) (min (Stot * (η - ε) / m) (s ⟨0, hm⟩ * gap0 / 3)))
      (min (s ⟨0, hm⟩ * ε₀ / 16) (s ⟨0, hm⟩ / 4)) with hδ
    have hmpos : (0 : ℝ) < m := by exact_mod_cast hm
    have hδpos : 0 < δ := by
      rw [hδ]
      have h1 : 0 < Stot * (η - ε) / m := by rw [hη, hε]; apply div_pos _ hmpos; nlinarith
      have h2 : 0 < s ⟨0, hm⟩ * ε := by rw [hε]; positivity
      have h3 : 0 < s ⟨0, hm⟩ * gap0 / 3 := by positivity
      have h4 : 0 < s ⟨0, hm⟩ * ε₀ / 16 := by positivity
      have h5 : 0 < s ⟨0, hm⟩ / 4 := by positivity
      have h6 : 0 < pc / 2 := by positivity
      simp only [lt_min_iff]
      exact ⟨⟨⟨h6, h2⟩, h1, h3⟩, h4, h5⟩
    have hd1 : δ ≤ pc / 2 := by rw [hδ]; simp only [min_le_iff, le_refl, true_or]
    have hd2 : δ ≤ s ⟨0, hm⟩ * ε := by rw [hδ]; simp only [min_le_iff, le_refl, true_or, or_true]
    have hd3 : δ ≤ Stot * (η - ε) / m := by
      rw [hδ]; simp only [min_le_iff, le_refl, true_or, or_true]
    have hd4 : δ ≤ s ⟨0, hm⟩ * gap0 / 3 := by
      rw [hδ]; simp only [min_le_iff, le_refl, true_or, or_true]
    have hd5 : δ ≤ s ⟨0, hm⟩ * ε₀ / 16 := by
      rw [hδ]; simp only [min_le_iff, le_refl, true_or, or_true]
    have hd6 : δ ≤ s ⟨0, hm⟩ / 4 := by
      rw [hδ]; simp only [min_le_iff, le_refl, true_or, or_true]
    have hεpos : 0 < ε := by rw [hε]; positivity
    obtain ⟨n, p, hp, σ, hNE, hmk, hopt⟩ := construction (δ := δ) (ε := ε) (η := η)
      s hh hhm hs hmono hR hcap hb hph hδpos (by linarith)
      (fun k hk => by
        have := hgapk k hk
        have e : 3 * δ / s ⟨0, hm⟩ ≤ gap0 := by
          rw [div_le_iff₀ hs0]; linarith
        exact e.trans this)
      (by rw [div_le_iff₀ hs0]; linarith)
      (by rw [hη, hε]; linarith)
      (by rw [le_div_iff₀ hmpos] at hd3; linarith)
    refine ⟨n, p, hp, σ, hNE, ?_⟩
    have ho := opt_nonneg hm p hp s hs
    have hdd : 2 * δ / s ⟨0, hm⟩ ≤ ε₀ / 8 := by rw [div_le_iff₀ hs0]; linarith
    have hdd' : 2 * δ / s ⟨0, hm⟩ ≤ 1 / 2 := by rw [div_le_iff₀ hs0]; linarith
    by_cases hc : LF s h hh hhm - ε₀ ≤ 0
    · have := mul_nonpos_of_nonpos_of_nonneg hc ho
      linarith
    · push Not at hc
      calc (LF s h hh hhm - ε₀) * optMakespan p s ≤ (LF s h hh hhm - ε₀) * (1 + η) :=
            mul_le_mul_of_nonneg_left hopt hc.le
        _ < R - 2 * δ / s ⟨0, hm⟩ := by rw [hη]; nlinarith
        _ < makespan p s h σ := hmk

end ZSL26T4

theorem solution (m h : ℕ) (s : Fin m → ℝ) (hh : 1 ≤ h) (hhm : h < m) (hs : ∀ i, 0 < s i)
    (hmono : StrictMono s) :
    Zhang2026SptLpt.LowerCmax s h (Zhang2026SptLpt.LF s h hh hhm) :=
  ZSL26T4.main m h s hh hhm hs hmono
