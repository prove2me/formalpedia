-- Prove2me | solution 1 for RecGaussColoring.Main.T15.alg_correct
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T20:05:36.762416+00:00
-- url     : https://prove2.me/submissions/0b705823-6452-4eba-a5aa-0cf0847283eb

import Definitions.hex_26.hex_7e.Def_RecGaussColoring_T15_Alg
import Definitions.hex_fc.hex_09.Def_RecGaussColoring_Main_Rounding
import Theorems.hex_d4.hex_2c.Thm_RecGaussColoring_Main_T15_sdp_correct
import Theorems.hex_7a.hex_1a.Thm_RecGaussColoring_Main_T15_threshold_correct
import Theorems.hex_82.hex_09.Thm_RecGaussColoring_Main_T15_trial_success

namespace RecGaussColoring.Main.T15A
open RecGaussColoring.Main RecGaussColoring.Main.T15

theorem getD_flatten_uniform {α : Type} (L : List (List α)) (n : ℕ) (hL : ∀ l ∈ L, l.length = n)
    (i j : ℕ) (hj : j < n) (d : α) :
    L.flatten.getD (i * n + j) d = (L.getD i []).getD j d := by
  induction L generalizing i with
  | nil => simp
  | cons a L ih =>
    have ha : a.length = n := hL a (by simp)
    have hL' : ∀ l ∈ L, l.length = n := fun l hl => hL l (by simp [hl])
    rcases i with _ | i
    · simp only [List.flatten_cons, zero_mul, zero_add, List.getD_cons_zero]
      rw [List.getD_append _ _ _ _ (by omega)]
    · simp only [List.flatten_cons, List.getD_cons_succ]
      rw [List.getD_append_right _ _ _ _ (by rw [ha]; nlinarith)]
      have : (i + 1) * n + j - a.length = i * n + j := by rw [ha]; ring_nf; omega
      rw [this, ih hL' i]

theorem adjOf_encGraph (I : Graph3) (i j : Fin I.n) :
    adjOf (encGraph I) I.n i j = true ↔ I.G.Adj i j := by
  classical
  unfold adjOf encGraph
  have h1 : 1 + i.val * I.n + j.val = (i.val * I.n + j.val) + 1 := by omega
  simp only [h1, List.getD_cons_succ]
  rw [List.flatMap_def]
  rw [getD_flatten_uniform _ I.n (by intro l hl; simp at hl; obtain ⟨a, rfl⟩ := hl; simp) _ _ j.isLt]
  have hi := i.isLt
  have hj := j.isLt
  by_cases h : I.G.Adj i j <;> simp [List.getD_eq_getElem?_getD, hi, hj, h]

theorem edge_enc (I : Graph3) (i j : Fin I.n) :
    edge (adjOf (encGraph I) I.n) i j = true ↔ I.G.Adj i j := by
  unfold edge
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, adjOf_encGraph]
  constructor
  · rintro ⟨_, h | h⟩
    · exact h
    · exact h.symm
  · intro h; exact ⟨h.ne, Or.inl h⟩

theorem edge_symm {n : ℕ} (adj : Fin n → Fin n → Bool) (i j : Fin n) : edge adj i j = edge adj j i := by
  unfold edge; cases adj i j <;> cases adj j i <;> by_cases h : i = j <;> simp [h, eq_comm]

/-! ## Greedy matching -/

def stepG {n : ℕ} (adj : Fin n → Fin n → Bool) (sel : Fin n → Bool) (M : List (Fin n × Fin n))
    (e : Fin n × Fin n) : List (Fin n × Fin n) :=
  if decide (e.1 < e.2) && sel e.1 && sel e.2 && edge adj e.1 e.2 &&
      !isMatched M e.1 && !isMatched M e.2 then M ++ [e] else M

theorem greedy_eq {n : ℕ} (adj : Fin n → Fin n → Bool) (sel : Fin n → Bool) :
    greedyMatching adj sel = (pairsList n).foldl (stepG adj sel) [] := rfl

theorem isMatched_iff {n : ℕ} (M : List (Fin n × Fin n)) (i : Fin n) :
    isMatched M i = true ↔ ∃ e ∈ M, e.1 = i ∨ e.2 = i := by
  unfold isMatched; simp

theorem fold_sub {n : ℕ} (adj : Fin n → Fin n → Bool) (sel : Fin n → Bool) (l : List (Fin n × Fin n)) :
    ∀ M, ∀ e ∈ M, e ∈ l.foldl (stepG adj sel) M := by
  induction l with
  | nil => intro M e he; simpa using he
  | cons a l ih =>
    intro M e he
    simp only [List.foldl_cons]
    apply ih
    unfold stepG; split_ifs <;> simp [he]

theorem fold_matched {n : ℕ} (adj : Fin n → Fin n → Bool) (sel : Fin n → Bool)
    (l : List (Fin n × Fin n)) (M : List (Fin n × Fin n)) (i : Fin n) (h : isMatched M i = true) :
    isMatched (l.foldl (stepG adj sel) M) i = true := by
  rw [isMatched_iff] at *
  obtain ⟨e, he, h⟩ := h
  exact ⟨e, fold_sub adj sel l M e he, h⟩

theorem fold_maximal {n : ℕ} (adj : Fin n → Fin n → Bool) (sel : Fin n → Bool)
    (l : List (Fin n × Fin n)) : ∀ M, ∀ e ∈ l, e.1 < e.2 → sel e.1 = true → sel e.2 = true →
      edge adj e.1 e.2 = true →
      isMatched (l.foldl (stepG adj sel) M) e.1 = true ∨
        isMatched (l.foldl (stepG adj sel) M) e.2 = true := by
  induction l with
  | nil => intro M e he; simp at he
  | cons a l ih =>
    intro M e he h12 hs1 hs2 hed
    simp only [List.foldl_cons]
    rcases List.mem_cons.1 he with rfl | he'
    · by_cases hm1 : isMatched M e.1 = true
      · left; exact fold_matched _ _ _ _ _ (by unfold stepG; split_ifs <;> simp_all [isMatched_iff])
      by_cases hm2 : isMatched M e.2 = true
      · right; exact fold_matched _ _ _ _ _ (by unfold stepG; split_ifs <;> simp_all [isMatched_iff])
      have hst : stepG adj sel M e = M ++ [e] := by
        unfold stepG; simp_all
      left
      apply fold_matched
      rw [hst, isMatched_iff]; exact ⟨e, by simp, Or.inl rfl⟩
    · exact ih _ e he' h12 hs1 hs2 hed

theorem mem_pairsList {n : ℕ} (i j : Fin n) : (i, j) ∈ pairsList n := by
  unfold pairsList; simp

theorem greedy_maximal {n : ℕ} (adj : Fin n → Fin n → Bool) (sel : Fin n → Bool) (i j : Fin n)
    (hij : i ≠ j) (hi : sel i = true) (hj : sel j = true) (he : edge adj i j = true) :
    isMatched (greedyMatching adj sel) i = true ∨ isMatched (greedyMatching adj sel) j = true := by
  rw [greedy_eq]
  rcases lt_or_gt_of_ne hij with h | h
  · exact fold_maximal adj sel _ [] (i, j) (mem_pairsList i j) h hi hj he
  · rw [edge_symm] at he
    exact (fold_maximal adj sel _ [] (j, i) (mem_pairsList j i) h hj hi he).symm

def disj {n : ℕ} (e f : Fin n × Fin n) : Prop :=
  e.1 ≠ f.1 ∧ e.1 ≠ f.2 ∧ e.2 ≠ f.1 ∧ e.2 ≠ f.2

theorem fold_inv {n : ℕ} (adj : Fin n → Fin n → Bool) (sel : Fin n → Bool)
    (l : List (Fin n × Fin n)) : ∀ M : List (Fin n × Fin n),
      (∀ e ∈ M, e.1 < e.2 ∧ sel e.1 = true ∧ sel e.2 = true ∧ edge adj e.1 e.2 = true) →
      M.Pairwise disj →
      (∀ e ∈ l.foldl (stepG adj sel) M,
          e.1 < e.2 ∧ sel e.1 = true ∧ sel e.2 = true ∧ edge adj e.1 e.2 = true) ∧
        (l.foldl (stepG adj sel) M).Pairwise disj := by
  induction l with
  | nil => intro M h1 h2; exact ⟨h1, h2⟩
  | cons a l ih =>
    intro M h1 h2
    simp only [List.foldl_cons]
    apply ih
    · unfold stepG
      split_ifs with hc
      · intro e he
        rcases List.mem_append.1 he with he | he
        · exact h1 e he
        · simp at he; subst he; simp_all
      · exact h1
    · unfold stepG
      split_ifs with hc
      · rw [List.pairwise_append]
        refine ⟨h2, by simp, ?_⟩
        intro e he f hf
        simp at hf; subst hf
        simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hc
        obtain ⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, hm1⟩, hm2⟩ := hc
        have n1 : ¬ (e.1 = f.1 ∨ e.2 = f.1) := by
          intro h; have := (isMatched_iff M f.1).2 ⟨e, he, h⟩; simp_all
        have n2 : ¬ (e.1 = f.2 ∨ e.2 = f.2) := by
          intro h; have := (isMatched_iff M f.2).2 ⟨e, he, h⟩; simp_all
        unfold disj; push Not at n1 n2; exact ⟨n1.1, n2.1, n1.2, n2.2⟩
      · exact h2

theorem greedy_inv {n : ℕ} (adj : Fin n → Fin n → Bool) (sel : Fin n → Bool) :
    (∀ e ∈ greedyMatching adj sel,
          e.1 < e.2 ∧ sel e.1 = true ∧ sel e.2 = true ∧ edge adj e.1 e.2 = true) ∧
        (greedyMatching adj sel).Pairwise disj := by
  rw [greedy_eq]; exact fold_inv adj sel _ [] (by simp) List.Pairwise.nil

/-- The output of the KMS step is independent. -/
theorem kmsRound_indep (I : Graph3) (sel : Fin I.n → Bool) (i j : Fin I.n)
    (hi : kmsRound (adjOf (encGraph I) I.n) sel i = true)
    (hj : kmsRound (adjOf (encGraph I) I.n) sel j = true) : ¬ I.G.Adj i j := by
  intro hadj
  unfold kmsRound at hi hj
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hi hj
  rcases greedy_maximal (adjOf (encGraph I) I.n) sel i j hadj.ne hi.1 hj.1
    ((edge_enc I i j).2 hadj) with h | h
  · rw [hi.2] at h; exact absurd h (by simp)
  · rw [hj.2] at h; exact absurd h (by simp)

end RecGaussColoring.Main.T15A


namespace RecGaussColoring.Main.T15A
open RecGaussColoring.Main RecGaussColoring.Main.T15

/-! ## The best-of-trials fold -/

theorem fold_best {n : ℕ} (S : ℕ → Fin n → Bool) (l : List ℕ) :
    ∀ init : Fin n → Bool,
      (∀ r ∈ l, setCard (S r) ≤ setCard
        (l.foldl (fun acc r => if setCard acc < setCard (S r) then S r else acc) init)) ∧
      (l.foldl (fun acc r => if setCard acc < setCard (S r) then S r else acc) init = init ∨
        ∃ r ∈ l, l.foldl (fun acc r => if setCard acc < setCard (S r) then S r else acc) init = S r) ∧
      setCard init ≤ setCard
        (l.foldl (fun acc r => if setCard acc < setCard (S r) then S r else acc) init) := by
  induction l with
  | nil => intro init; simp
  | cons a l ih =>
    intro init
    simp only [List.foldl_cons]
    set init' := if setCard init < setCard (S a) then S a else init with hinit'
    obtain ⟨h1, h2, h3⟩ := ih init'
    have ha : setCard (S a) ≤ setCard init' := by
      rw [hinit']; split_ifs with h
      · exact le_rfl
      · omega
    have hi : setCard init ≤ setCard init' := by
      rw [hinit']; split_ifs with h
      · omega
      · exact le_rfl
    refine ⟨?_, ?_, le_trans hi h3⟩
    · intro r hr
      rcases List.mem_cons.1 hr with rfl | hr
      · exact le_trans ha h3
      · exact h1 r hr
    · rcases h2 with h | ⟨r, hr, h⟩
      · rw [h, hinit']
        split_ifs
        · right; exact ⟨a, by simp, rfl⟩
        · left; rfl
      · right; exact ⟨r, by simp [hr], h⟩

/-! ## Block decomposition of coin strings -/

theorem blk_lt {m T r k : ℕ} (hr : r < m) (hk : k < T) : r * T + k < m * T := by
  calc r * T + k < r * T + T := by omega
    _ = (r + 1) * T := by ring
    _ ≤ m * T := Nat.mul_le_mul_right _ hr

def blk (m T K : ℕ) (s : Fin (m * T + K) → Bool) : (Fin m → Fin T → Bool) × (Fin K → Bool) :=
  (fun r k => s ⟨r * T + k, by have := blk_lt r.isLt k.isLt; omega⟩,
   fun j => s ⟨m * T + j, by omega⟩)

theorem blk_bij (m T K : ℕ) : Function.Bijective (blk m T K) := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨?_, ?_⟩
  · intro s s' h
    funext i
    by_cases hi : i.val < m * T
    · have hT : 0 < T := by
        rcases Nat.eq_zero_or_pos T with h0 | h0
        · subst h0; simp at hi
        · exact h0
      have hr : i.val / T < m := (Nat.div_lt_iff_lt_mul hT).2 hi
      have hk : i.val % T < T := Nat.mod_lt _ hT
      have := congrFun (congrFun (congrArg Prod.fst h) ⟨i.val / T, hr⟩) ⟨i.val % T, hk⟩
      simp only [blk] at this
      have he : i = ⟨i.val / T * T + i.val % T, by have := blk_lt hr hk; omega⟩ := by
        ext; simp [Nat.div_add_mod']
      rw [he]; exact this
    · have hj : i.val - m * T < K := by omega
      have := congrFun (congrArg Prod.snd h) ⟨i.val - m * T, hj⟩
      simp only [blk] at this
      have he : i = ⟨m * T + (i.val - m * T), by omega⟩ := by ext; simp; omega
      rw [he]; exact this
  · simp [Fintype.card_prod, pow_add, pow_mul, mul_comm]
    rw [← pow_mul, ← pow_mul, mul_comm]

theorem card_blk_filter (m T K : ℕ) (P : (Fin m → Fin T → Bool) × (Fin K → Bool) → Prop)
    [DecidablePred P] :
    (Finset.univ.filter fun s : Fin (m * T + K) → Bool => P (blk m T K s)).card =
      (Finset.univ.filter P).card := by
  apply Finset.card_equiv (Equiv.ofBijective _ (blk_bij m T K))
  intro s; simp

theorem card_allfail (m T K : ℕ) (Q : (Fin T → Bool) → Prop) [DecidablePred Q] :
    (Finset.univ.filter fun p : (Fin m → Fin T → Bool) × (Fin K → Bool) => ∀ r, Q (p.1 r)).card =
      (Finset.univ.filter Q).card ^ m * 2 ^ K := by
  have : (Finset.univ.filter fun p : (Fin m → Fin T → Bool) × (Fin K → Bool) => ∀ r, Q (p.1 r)) =
      (Fintype.piFinset fun _ : Fin m => Finset.univ.filter Q) ×ˢ Finset.univ := by
    ext p; simp [Fintype.mem_piFinset]
  rw [this, Finset.card_product, Fintype.card_piFinset]
  simp

/-- Reading `n` samples at offset `off` is the same as reading them from the block at `off`. -/
theorem gaussVec_shift (n b : ℕ) (coins : ℕ → Bool) (off : ℕ) :
    gaussVec n b coins off =
      gaussVec n b (CongruencyTU.extendCoins (fun k : Fin (n * b) => coins (off + k.val))) 0 := by
  funext k
  unfold gaussVec
  congr 1
  funext j
  have hlt : k.val * b + j.val < n * b := blk_lt k.isLt j.isLt
  simp [CongruencyTU.extendCoins, hlt, Nat.add_assoc]

end RecGaussColoring.Main.T15A


namespace RecGaussColoring.Main.T15A
open RecGaussColoring.Main RecGaussColoring.Main.T15

theorem alg_encGraph (c : ℚ) (I : Graph3) (coins : ℕ → Bool) :
    alg c (encGraph I) coins = algCore c I.n (adjOf (encGraph I) I.n) coins := by
  rfl

theorem algCore_good (c : ℚ) (I : Graph3) (coins : ℕ → Bool) (A : ℝ)
    (h : ∃ r < numTrials I.n, A ≤ (setCard (trialSet (adjOf (encGraph I) I.n)
        (factor I.n (sdpOut I.n (adjOf (encGraph I) I.n)) (sampBits I.n)) (thresh c I.n)
        (sampBits I.n) coins (r * trialCoins I.n)) : ℝ)) :
    ∃ S : Finset (Fin I.n), DecodesSet I (algCore c I.n (adjOf (encGraph I) I.n) coins) S ∧
      Independent I S ∧ A ≤ (S.card : ℝ) := by
  obtain ⟨r, hr, hA⟩ := h
  set S' : ℕ → Fin I.n → Bool := fun r => trialSet (adjOf (encGraph I) I.n)
        (factor I.n (sdpOut I.n (adjOf (encGraph I) I.n)) (sampBits I.n)) (thresh c I.n)
        (sampBits I.n) coins (r * trialCoins I.n) with hS'
  obtain ⟨h1, h2, -⟩ := fold_best S' (List.range (numTrials I.n)) (fun _ => false)
  set best := (List.range (numTrials I.n)).foldl
    (fun acc r => if setCard acc < setCard (S' r) then S' r else acc) (fun _ => false) with hbest
  have hcore : algCore c I.n (adjOf (encGraph I) I.n) coins =
      (List.finRange I.n).map fun i => if best i then 1 else 0 := rfl
  refine ⟨Finset.univ.filter fun i => best i = true, ?_, ?_, ?_⟩
  · rw [hcore]
    refine ⟨by simp, fun i => ?_⟩
    have hi := i.isLt
    simp [List.getD_eq_getElem?_getD, hi]
  · intro i hi j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
    rcases h2 with h | ⟨r', -, h⟩
    · rw [h] at hi; simp at hi
    · rw [h] at hi hj
      simp only [hS'] at hi hj
      unfold trialSet at hi hj
      exact kmsRound_indep I _ i j hi hj
  · have := h1 r (List.mem_range.2 hr)
    have hc : (Finset.univ.filter fun i => best i = true).card = setCard best := rfl
    rw [hc]
    exact le_trans hA (by exact_mod_cast this)

theorem trialSet_shift {n : ℕ} (adj : Fin n → Fin n → Bool) (Mt : Matrix (Fin n) (Fin n) ℚ)
    (t : ℚ) (b : ℕ) (coins : ℕ → Bool) (off : ℕ) :
    trialSet adj Mt t b coins off =
      trialSet adj Mt t b (CongruencyTU.extendCoins (fun k : Fin (n * b) => coins (off + k.val))) 0 := by
  unfold trialSet
  rw [gaussVec_shift n b coins off]

theorem exp_bound (n : ℕ) (hn : 2048 ≤ n) : Real.exp (-((n : ℝ) / 32)) ≤ 1 / (n : ℝ) := by
  have hn' : (2048 : ℝ) ≤ n := by exact_mod_cast hn
  have hx : (0 : ℝ) ≤ (n : ℝ) / 32 := by positivity
  have hq := Real.quadratic_le_exp_of_nonneg hx
  have hle : (n : ℝ) ≤ Real.exp ((n : ℝ) / 32) := by nlinarith
  rw [Real.exp_neg, inv_eq_one_div]
  exact one_div_le_one_div_of_le (by positivity) hle

open Classical in
theorem alg_correct_pf (c : ℚ) (hc : 0 < c) (hcD : (c : ℝ) < cDagger) :
  ∃ n₀ : ℕ, ∀ (I : Graph3), SparseDomain (sparseExponent c) n₀ I →
    ∀ N : ℕ, coinBudget I.n ≤ N →
      1 - 1 / (I.n : ℚ) ≤
        ((Finset.univ.filter fun s : Fin N → Bool =>
            GoodIndependent (1/16) (independentExponent c) I
              (alg c (encGraph I) (CongruencyTU.extendCoins s))).card : ℚ) / 2 ^ N := by
  classical
  have hc' : (0 : ℝ) < c := by exact_mod_cast hc
  obtain ⟨n₁, hthr⟩ := threshold_correct c hc
  obtain ⟨n₂, htri⟩ := trial_success (c : ℝ) hc' hcD
  refine ⟨max (max n₁ n₂) 2048, ?_⟩
  intro I hI N hN
  obtain ⟨h3c, hdeg, hn0⟩ := hI
  have hn1 : n₁ ≤ I.n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn0
  have hn2 : n₂ ≤ I.n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn0
  have hn : 2048 ≤ I.n := le_trans (le_max_right _ _) hn0
  obtain ⟨t, ht0, htPhi, htq⟩ := hthr I.n hn1
  obtain ⟨hWs, hWpsd, hWd, hWe⟩ := sdp_correct I (by omega) h3c
  have hT := htri I ⟨h3c, hdeg, hn2⟩ _ hWs hWpsd hWd hWe (thresh c I.n) t ht0 htPhi htq
  obtain ⟨K, rfl⟩ : ∃ K, N = numTrials I.n * trialCoins I.n + K :=
    ⟨N - numTrials I.n * trialCoins I.n, by unfold coinBudget at hN; omega⟩
  set adj := adjOf (encGraph I) I.n with hadj
  set Mt := factor I.n (sdpOut I.n adj) (sampBits I.n) with hMt
  set A : ℝ := (1/16 : ℝ) * (I.n : ℝ) ^ ((4 + 3 * (c:ℝ)) / (5 + 3 * (c:ℝ))) with hAdef
  set T := trialCoins I.n with hTdef
  set m := numTrials I.n with hmdef
  -- good blocks
  set goodT : (Fin T → Bool) → Prop := fun x =>
    A ≤ (setCard (trialSet adj Mt (thresh c I.n) (sampBits I.n) (CongruencyTU.extendCoins x) 0) : ℝ)
    with hgoodT
  have hexp : independentExponent (c:ℝ) = (4 + 3 * (c:ℝ)) / (5 + 3 * (c:ℝ)) := by
    unfold independentExponent; field_simp; ring
  -- a good block yields a good output
  have himp : ∀ s : Fin (m * T + K) → Bool, (∃ r, goodT ((blk m T K s).1 r)) →
      GoodIndependent (1/16) (independentExponent c) I (alg c (encGraph I) (CongruencyTU.extendCoins s)) := by
    rintro s ⟨r, hr⟩
    rw [alg_encGraph]
    obtain ⟨S, h1, h2, h3⟩ := algCore_good c I (CongruencyTU.extendCoins s) A
      ⟨r.val, r.isLt, by
        have hsh : trialSet adj Mt (thresh c I.n) (sampBits I.n) (CongruencyTU.extendCoins s)
            (r.val * trialCoins I.n) =
            trialSet adj Mt (thresh c I.n) (sampBits I.n)
              (CongruencyTU.extendCoins ((blk m T K s).1 r)) 0 := by
          rw [trialSet_shift]
          have hfun : (fun k : Fin (I.n * sampBits I.n) =>
              CongruencyTU.extendCoins s (r.val * trialCoins I.n + k.val)) = (blk m T K s).1 r := by
            funext k
            have hlt : r.val * T + k.val < m * T := blk_lt r.isLt k.isLt
            have hlt' : r.val * T + k.val < m * T + K := by omega
            simp only [CongruencyTU.extendCoins, blk, hTdef] at hlt' ⊢
            rw [dif_pos hlt']
          rw [hfun]
          rfl
        rw [hsh]; exact hr⟩
    refine ⟨S, h1, h2, ?_⟩
    rw [hexp]; exact h3
  -- counting
  have hcount : ((Finset.univ.filter fun s : Fin (m * T + K) → Bool =>
        GoodIndependent (1/16) (independentExponent c) I
          (alg c (encGraph I) (CongruencyTU.extendCoins s))).card : ℝ) ≥
      2 ^ (m * T + K) - ((Finset.univ.filter fun x => ¬ goodT x).card : ℝ) ^ m * 2 ^ K := by
    have h1 : (Finset.univ.filter fun s : Fin (m * T + K) → Bool => ∃ r, goodT ((blk m T K s).1 r)) ⊆
        (Finset.univ.filter fun s : Fin (m * T + K) → Bool =>
          GoodIndependent (1/16) (independentExponent c) I
            (alg c (encGraph I) (CongruencyTU.extendCoins s))) := by
      intro s hs; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢; exact himp s hs
    have h2 := Finset.card_le_card h1
    rw [card_blk_filter m T K (fun p => ∃ r, goodT (p.1 r))] at h2
    have h3 := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset ((Fin m → Fin T → Bool) × (Fin K → Bool))))
      (fun p => ∃ r, goodT (p.1 r))
    have h4 : (Finset.univ.filter fun p : (Fin m → Fin T → Bool) × (Fin K → Bool) =>
        ¬ ∃ r, goodT (p.1 r)) = Finset.univ.filter fun p => ∀ r, ¬ goodT (p.1 r) := by
      ext p; simp
    rw [h4, card_allfail m T K (fun x => ¬ goodT x)] at h3
    have h5 : (Finset.univ : Finset ((Fin m → Fin T → Bool) × (Fin K → Bool))).card =
        2 ^ (m * T + K) := by
      simp [Fintype.card_prod, pow_add, pow_mul, mul_comm]
      rw [← pow_mul, ← pow_mul, mul_comm]
    rw [h5] at h3
    have h6 : ((Finset.univ.filter fun p : (Fin m → Fin T → Bool) × (Fin K → Bool) =>
        ∃ r, goodT (p.1 r)).card : ℝ) + ((Finset.univ.filter fun x => ¬ goodT x).card : ℝ) ^ m * 2 ^ K
        = 2 ^ (m * T + K) := by exact_mod_cast h3
    have h7 : ((Finset.univ.filter fun p : (Fin m → Fin T → Bool) × (Fin K → Bool) =>
        ∃ r, goodT (p.1 r)).card : ℝ) ≤ ((Finset.univ.filter fun s : Fin (m * T + K) → Bool =>
          GoodIndependent (1/16) (independentExponent c) I
            (alg c (encGraph I) (CongruencyTU.extendCoins s))).card : ℝ) := by exact_mod_cast h2
    linarith
  -- the block failure probability
  set G := ((Finset.univ.filter goodT).card : ℝ) with hG
  have hGc : ((Finset.univ.filter fun x => ¬ goodT x).card : ℝ) = 2 ^ T - G := by
    have := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin T → Bool))) goodT
    simp only [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at this
    have : (G + ((Finset.univ.filter fun x => ¬ goodT x).card : ℝ)) = 2 ^ T := by
      rw [hG]; exact_mod_cast this
    linarith
  have hT' : (1/32 : ℝ) * (I.n : ℝ) ^ (-1 / (5 + 3 * (c:ℝ))) ≤ G / 2 ^ T := hT
  have hn'' : (2048:ℝ) ≤ I.n := by exact_mod_cast hn
  have hnpos : (0 : ℝ) < I.n := by linarith
  have hπ : 1 / (I.n : ℝ) ≤ (I.n : ℝ) ^ (-1 / (5 + 3 * (c:ℝ))) := by
    rw [one_div, ← Real.rpow_neg_one]
    apply Real.rpow_le_rpow_of_exponent_le (by linarith)
    rw [le_div_iff₀ (by positivity)]; nlinarith
  set q := (2 ^ T - G) / 2 ^ T with hq
  have h2T : (0 : ℝ) < 2 ^ T := by positivity
  have hG0 : G ≤ 2 ^ T := by
    rw [hG]
    have := Finset.card_le_univ (Finset.univ.filter goodT)
    simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at this
    exact_mod_cast this
  have hq0 : 0 ≤ q := div_nonneg (by linarith) h2T.le
  have hq1 : q ≤ 1 - 1 / (32 * I.n) := by
    rw [hq, sub_div, div_self h2T.ne']
    have : 1 / (32 * (I.n : ℝ)) = (1/32) * (1 / I.n) := by field_simp
    rw [this]; nlinarith
  have hqm : q ^ m ≤ 1 / (I.n : ℝ) := by
    have hx : 0 ≤ 1 - 1 / (32 * (I.n : ℝ)) := by
      have : 1 / (32 * (I.n : ℝ)) ≤ 1 := by
        rw [div_le_one (by positivity)]; nlinarith
      linarith
    calc q ^ m ≤ (1 - 1 / (32 * (I.n : ℝ))) ^ m := pow_le_pow_left₀ hq0 hq1 m
      _ ≤ Real.exp (-(1 / (32 * (I.n : ℝ)))) ^ m := by
          apply pow_le_pow_left₀ hx
          have := Real.add_one_le_exp (-(1 / (32 * (I.n : ℝ)))); linarith
      _ = Real.exp (-((I.n : ℝ) / 32)) := by
          rw [← Real.exp_nat_mul, hmdef, numTrials]
          congr 1; push_cast; field_simp
      _ ≤ 1 / (I.n : ℝ) := exp_bound I.n hn
  -- conclude
  have hmain : (1 - 1 / (I.n : ℝ)) ≤
      ((Finset.univ.filter fun s : Fin (m * T + K) → Bool =>
        GoodIndependent (1/16) (independentExponent c) I
          (alg c (encGraph I) (CongruencyTU.extendCoins s))).card : ℝ) / 2 ^ (m * T + K) := by
    rw [le_div_iff₀ (by positivity)]
    have hpow : (2 : ℝ) ^ (m * T + K) = (2 ^ T) ^ m * 2 ^ K := by
      rw [pow_add, mul_comm m T, pow_mul]
    have hbad : ((Finset.univ.filter fun x => ¬ goodT x).card : ℝ) ^ m * 2 ^ K =
        q ^ m * 2 ^ (m * T + K) := by
      rw [hGc, hpow, hq, div_pow]; field_simp
    have h2N : (0:ℝ) < 2 ^ (m * T + K) := by positivity
    nlinarith
  have key : ((1 - 1 / (I.n : ℚ) : ℚ) : ℝ) ≤
      ((((Finset.univ.filter fun s : Fin (m * T + K) → Bool =>
        GoodIndependent (1/16) (independentExponent c) I
          (alg c (encGraph I) (CongruencyTU.extendCoins s))).card : ℚ) / 2 ^ (m * T + K) : ℚ) : ℝ) := by
    push_cast; exact hmain
  exact (Rat.cast_le (K := ℝ)).mp key

end RecGaussColoring.Main.T15A


open RecGaussColoring.Main RecGaussColoring.Main.T15 in
open Classical in
theorem solution (c : ℚ) (hc : 0 < c) (hcD : (c : ℝ) < cDagger) :
  ∃ n₀ : ℕ, ∀ (I : Graph3), SparseDomain (sparseExponent c) n₀ I →
    ∀ N : ℕ, coinBudget I.n ≤ N →
      1 - 1 / (I.n : ℚ) ≤
        ((Finset.univ.filter fun s : Fin N → Bool =>
            GoodIndependent (1/16) (independentExponent c) I
              (alg c (encGraph I) (CongruencyTU.extendCoins s))).card : ℚ) / 2 ^ N :=
  RecGaussColoring.Main.T15A.alg_correct_pf c hc hcD
