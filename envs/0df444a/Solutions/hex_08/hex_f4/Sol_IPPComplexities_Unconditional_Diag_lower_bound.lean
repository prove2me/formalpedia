-- Prove2me | solution 1 for IPPComplexities.Unconditional.Diag.lower_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T18:46:47.898116+00:00
-- url     : https://prove2.me/submissions/512d8a7b-b913-47ca-8009-2ebb8641ab58

import Theorems.hex_a1.hex_0a.Thm_IPPComplexities_Unconditional_Diag_exists_test
import Theorems.hex_ab.hex_c7.Thm_IPPComplexities_Unconditional_Diag_ball_card
import Theorems.hex_66.hex_58.Thm_IPPComplexities_Unconditional_Diag_sample_exists
import Theorems.hex_db.hex_2d.Thm_IPPComplexities_Unconditional_Diag_verifier_codeLaw
namespace IPPComplexities.Unconditional.Diag.Lower
open IPPComplexities.Unconditional IPPComplexities.Unconditional.Diag
lemma idx_lt (w : List Bool) : idx w < 2 ^ w.length := by
  induction w with
  | nil => simp [idx]
  | cons b w ih => simp only [idx, List.length_cons, pow_succ]; split <;> omega
lemma bit_add_two (b m i : ℕ) (hb : b ≤ 1) : bit (b + 2 * m) (i + 1) = bit m i := by
  unfold bit
  rw [Nat.pow_succ', ← Nat.div_div_eq_div_mul, show (b + 2 * m) / 2 = m by omega]
lemma bit_add_two_zero (b m : ℕ) (hb : b ≤ 1) : bit (b + 2 * m) 0 = b := by
  unfold bit; simp; omega
lemma bit_idx (w : List Bool) (i : ℕ) (hi : i < w.length) :
    bit (idx w) i = if w[i] then 1 else 0 := by
  induction w generalizing i with
  | nil => simp at hi
  | cons b w ih =>
    cases i with
    | zero => simp only [idx]; rw [bit_add_two_zero _ _ (by split <;> omega)]; simp
    | succ i =>
      simp only [idx]; rw [bit_add_two _ _ _ (by split <;> omega)]
      simp only [List.getElem_cons_succ]
      exact ih i (by simpa using hi)
lemma idx_inj (w w' : List Bool) (h : w.length = w'.length) (he : idx w = idx w') : w = w' := by
  induction w generalizing w' with
  | nil => cases w' with
    | nil => rfl
    | cons _ _ => simp at h
  | cons b w ih => cases w' with
    | nil => simp at h
    | cons b' w' =>
      simp only [idx] at he
      have h1 : b = b' := by cases b <;> cases b' <;> simp at he ⊢ <;> omega
      subst h1
      rw [ih w' (by simpa using h) (by cases b <;> simp at he ⊢ <;> omega)]
lemma bit_succ_div (x i : ℕ) : bit x (i + 1) = bit (x / 2) i := by
  unfold bit; rw [pow_succ, Nat.div_div_eq_div_mul, mul_comm]
lemma idx_ofFn_bits (n x : ℕ) (hx : x < 2 ^ n) :
    idx (List.ofFn (fun i : Fin n => decide (bit x i = 1))) = x := by
  induction n generalizing x with
  | zero => simp at hx; subst hx; simp [idx]
  | succ n ih =>
    rw [List.ofFn_succ]
    simp only [idx, Fin.val_zero, Fin.val_succ]
    have : (fun i : Fin n => decide (bit x (i + 1) = 1)) = (fun i : Fin n => decide (bit (x / 2) i = 1)) := by
      funext i; rw [bit_succ_div]
    rw [this, ih (x / 2) (by rw [pow_succ] at hx; omega)]
    have : bit x 0 = x % 2 := by simp [bit]
    by_cases h : x % 2 = 1 <;> simp [this, h] <;> omega
lemma idx_surj {n : ℕ} (x : ℕ) (hx : x < 2 ^ n) : ∃ y : Input n, idx (inputList y) = x :=
  ⟨fun i => decide (bit x i = 1), idx_ofFn_bits n x hx⟩
lemma idx_lt_input {n : ℕ} (y : Input n) : idx (inputList y) < 2 ^ n := by
  have := idx_lt (inputList y); simpa [inputList] using this
lemma idx_inj_input {n : ℕ} (y y' : Input n) (h : idx (inputList y) = idx (inputList y')) : y = y' := by
  have := idx_inj _ _ (by simp [inputList]) h
  simpa [inputList] using this
lemma digits_sum (B : ℕ) (hB : 0 < B) : ∀ (K : ℕ) (a : ℕ → ℕ), (∀ m < K, a m < B) →
    (∑ m ∈ Finset.range K, a m * B ^ m) < B ^ K ∧
      ∀ i < K, (∑ m ∈ Finset.range K, a m * B ^ m) / B ^ i % B = a i := by
  intro K
  induction K with
  | zero => intro a _; simp
  | succ K ih =>
    intro a ha
    obtain ⟨h1, h2⟩ := ih (fun m => a (m + 1)) (fun m hm => ha (m + 1) (by omega))
    have hs : (∑ m ∈ Finset.range (K + 1), a m * B ^ m) =
        a 0 + B * ∑ m ∈ Finset.range K, a (m + 1) * B ^ m := by
      rw [Finset.sum_range_succ', Finset.mul_sum]
      simp only [pow_zero, mul_one, pow_succ]
      rw [add_comm]; congr 1; apply Finset.sum_congr rfl; intro m _; ring
    have ha0 := ha 0 (by omega)
    set X := ∑ m ∈ Finset.range K, a (m + 1) * B ^ m
    rw [hs]
    refine ⟨?_, ?_⟩
    · calc a 0 + B * X < B * (X + 1) := by nlinarith
        _ ≤ B * B ^ K := Nat.mul_le_mul_left _ (by omega)
        _ = B ^ (K + 1) := by ring
    · intro i hi
      cases i with
      | zero => simp; exact Nat.mod_eq_of_lt ha0
      | succ i =>
        rw [Nat.pow_succ', ← Nat.div_div_eq_div_mul,
          show (a 0 + B * X) / B = X by rw [Nat.add_mul_div_left _ _ hB, Nat.div_eq_of_lt ha0]; simp]
        exact h2 i (by omega)
def dig (n : ℕ) (T : Fin (samples n) → CT n) (m : ℕ) : ℕ :=
  if h : m / slots n < samples n then
    (T ⟨m / slots n, h⟩ ⟨m % slots n, Nat.mod_lt _ (by unfold slots; positivity)⟩ : ℕ)
  else 0
def assemble (n : ℕ) (T : Fin (samples n) → CT n) : ℕ :=
  ∑ m ∈ Finset.range (samples n * slots n), dig n T m * (2 ^ width n) ^ m
lemma dig_lt (n : ℕ) (T : Fin (samples n) → CT n) (m : ℕ) : dig n T m < 2 ^ width n := by
  unfold dig; split
  · exact Fin.isLt _
  · positivity
lemma assemble_lt (n : ℕ) (T : Fin (samples n) → CT n) : assemble n T < 2 ^ codeLen n := by
  have := (digits_sum (2 ^ width n) (by positivity) (samples n * slots n) (dig n T)
    (fun m _ => dig_lt n T m)).1
  unfold assemble; unfold codeLen
  calc _ < _ := this
    _ = _ := by rw [← pow_mul]; ring_nf
lemma label_assemble (n : ℕ) (T : Fin (samples n) → CT n) (j : Fin (samples n)) (pos : ℕ)
    (hpos : pos < slots n) : label n (assemble n T) j pos = (T j ⟨pos, hpos⟩ : ℕ) := by
  have hD : 0 < slots n := by unfold slots; positivity
  have hm : (j : ℕ) * slots n + pos < samples n * slots n := by
    have := j.isLt
    calc (j : ℕ) * slots n + pos < (j + 1) * slots n := by nlinarith
      _ ≤ samples n * slots n := Nat.mul_le_mul_right _ this
  have := (digits_sum (2 ^ width n) (by positivity) (samples n * slots n) (dig n T)
    (fun m _ => dig_lt n T m)).2 _ hm
  unfold label
  rw [pow_mul]
  unfold assemble
  rw [this]
  unfold dig
  have e1 : ((j : ℕ) * slots n + pos) / slots n = j := by
    rw [add_comm, Nat.add_mul_div_right _ _ hD, Nat.div_eq_of_lt hpos]; simp
  have e2 : ((j : ℕ) * slots n + pos) % slots n = pos := by
    rw [add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hpos]
  rw [dif_pos (by rw [e1]; exact j.isLt)]
  congr 2 <;> simp [e1, e2]
lemma runWith_congr (lab₁ lab₂ : ℕ → ℕ) (x P L : ℕ) (h : ∀ p < 2 ^ L, lab₁ p = lab₂ p) :
    ∀ f pos τ, f ≤ L → pos < 2 ^ (L + 1 - f) →
      runWith lab₁ x P f pos τ = runWith lab₂ x P f pos τ := by
  intro f
  induction f with
  | zero => intro pos τ _ _; simp [runWith]
  | succ f ih =>
    intro pos τ hf hpos
    have hp : pos < 2 ^ L := lt_of_lt_of_le hpos (Nat.pow_le_pow_right (by norm_num) (by omega))
    have e : 2 ^ (L + 1 - f) = 2 * 2 ^ (L + 1 - (f + 1)) := by
      rw [← Nat.pow_succ']; congr 1; omega
    have hb : ∀ a i, bit a i ≤ 1 := fun a i => by unfold bit; omega
    have H : ∀ b, b ≤ 1 → 2 * pos + b < 2 ^ (L + 1 - f) := fun b hb => by rw [e]; omega
    simp only [runWith, h pos hp]
    split_ifs <;> first | rfl | exact ih _ _ (by omega) (H _ (hb _ _)) | exact ih _ _ (by omega) (H 0 (by omega)) | exact ih _ _ (by omega) (H 1 le_rfl)
lemma runCode_assemble (n : ℕ) (T : Fin (samples n) → CT n) (j : Fin (samples n)) (x P : ℕ) :
    runCode n (assemble n T) j x P = runCT n (T j) x P := by
  unfold runCode runCT
  apply runWith_congr _ _ x P (dep n + 1)
  · intro p hp
    have hp' : p < slots n := hp
    rw [dif_pos hp', label_assemble n T j p hp']
  · exact le_rfl
  · simp
lemma vp_sum {n : ℕ} (W : Verifier n) (y : Input n) (P : Prover) :
    verdictProbability W y P true + verdictProbability W y P false = 1 := by
  unfold verdictProbability
  set p := (execution W y P).map Outcome.verdict
  have h := p.tsum_coe
  rw [tsum_bool] at h
  rw [← ENNReal.toReal_add (p.apply_ne_top _) (p.apply_ne_top _), add_comm, h]
  simp
lemma acceptCount_eq (n : ℕ) (T : Fin (samples n) → CT n) (x P : ℕ) :
    acceptCount n (assemble n T) x P =
      (Finset.univ.filter (fun j : Fin (samples n) => runCT n (T j) x P = true)).card := by
  unfold acceptCount
  rw [Finset.card_filter, Finset.card_filter,
    Finset.sum_range (fun j => if runCode n (assemble n T) j x P = true then 1 else 0)]
  apply Finset.sum_congr rfl
  intro j _
  rw [runCode_assemble]
theorem core : ∃ N0 : ℕ, ∀ n, N0 ≤ n → ∀ S, Test n S → ∀ (W : Verifier n) (q c : ℕ),
    Bounded W q c → q + c ≤ dep n →
    (∀ y : Input n, bit S (idx (inputList y)) = 1 →
      ∃ P : Prover, (2 : ℝ) / 3 ≤ verdictProbability W y P true) →
    (∀ y : Input n, (∀ y' : Input n, bit S (idx (inputList y')) = 1 → (1 / 16 : ℝ) < hamming y y') →
      ∀ P : Prover, (2 : ℝ) / 3 ≤ verdictProbability W y P false) → False := by
  obtain ⟨Nb, hball⟩ := ball_card
  refine ⟨Nb, fun n hn S hS W q c hB hd hcomp hsound => ?_⟩
  classical
  obtain ⟨μ, hpure, hkuhn⟩ := verifier_codeLaw n W q c hB hd
  have hPy : ∀ y : Input n, bit S (idx (inputList y)) = 1 → ∃ P < 2 ^ slots n,
      (2 : ℝ) / 3 ≤ ∑ T, (μ T).toReal * (if runCT n T (idx (inputList y)) P then 1 else 0) := by
    intro y hy
    obtain ⟨Pb, hPb⟩ := hcomp y hy
    obtain ⟨P, hP, hle⟩ := hkuhn y Pb
    exact ⟨P, hP, hPb.trans hle⟩
  choose! Py hPylt hPyge using hPy
  have hfar : ∀ y : Input n,
      (∀ y' : Input n, bit S (idx (inputList y')) = 1 → (1 / 16 : ℝ) < hamming y y') → ∀ P : ℕ,
      ∑ T, (μ T).toReal * (if runCT n T (idx (inputList y)) P then 1 else 0) ≤ 1 / 3 := by
    intro y hy P
    have h1 := hsound y hy (pureProver P)
    have h2 := vp_sum W y (pureProver P)
    rw [← hpure y P]; linarith
  let E := Input n ⊕ (Input n × Fin (2 ^ slots n))
  let f : E → CT n → Bool := fun e T => match e with
    | .inl y => runCT n T (idx (inputList y)) (Py y)
    | .inr (y, P) => runCT n T (idx (inputList y)) P
  let lower : E → Prop := fun e => match e with
    | .inl y => bit S (idx (inputList y)) = 1
    | .inr _ => False
  let upper : E → Prop := fun e => match e with
    | .inl _ => False
    | .inr (y, _) => ∀ y' : Input n, bit S (idx (inputList y')) = 1 → (1 / 16 : ℝ) < hamming y y'
  have hcard : Fintype.card E ≤ 2 ^ (n + slots n + 1) := by
    simp only [E, Fintype.card_sum, Fintype.card_prod, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin]
    rw [pow_add, pow_add]
    have := Nat.one_le_two_pow (n := slots n)
    nlinarith [Nat.one_le_two_pow (n := n)]
  obtain ⟨T, hT⟩ := sample_exists μ f lower upper (n + slots n + 1) (samples n) (by omega) hcard
    (by unfold samples; omega)
    (by
      intro e he
      rcases e with y | ⟨y, P⟩
      · exact hPyge y he
      · exact he.elim)
    (by
      intro e he
      rcases e with y | ⟨y, P⟩
      · exact he.elim
      · exact hfar y he P)
  apply hS.2 (assemble n T) (assemble_lt n T)
  constructor
  · 
    set NF := Finset.univ.filter (fun y : Input n =>
      ¬ ∀ y' : Input n, bit S (idx (inputList y')) = 1 → (1 / 16 : ℝ) < hamming y y')
    set MS := Finset.univ.filter (fun y : Input n => bit S (idx (inputList y)) = 1)
    have hsub : (Finset.range (2 ^ n)).filter (fun x => inD n (assemble n T) x) ⊆
        NF.image (fun y => idx (inputList y)) := by
      intro x hx
      rw [Finset.mem_filter, Finset.mem_range] at hx
      obtain ⟨y, rfl⟩ := idx_surj x hx.1
      rw [Finset.mem_image]
      refine ⟨y, ?_, rfl⟩
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, fun hy => ?_⟩
      obtain ⟨P, hP, hcnt⟩ := hx.2
      have h' : 2 * (Finset.univ.filter
          (fun j : Fin (samples n) => runCT n (T j) (idx (inputList y)) P = true)).card < samples n :=
        (hT (.inr (y, ⟨P, hP⟩))).2 hy
      rw [acceptCount_eq] at hcnt
      omega
    have hNF : NF ⊆ MS.biUnion (fun y' => Finset.univ.filter (fun y : Input n => hamming y y' ≤ 1 / 16)) := by
      intro y hy
      rw [Finset.mem_filter] at hy
      push Not at hy
      obtain ⟨y', hy', hh⟩ := hy.2
      rw [Finset.mem_biUnion]
      exact ⟨y', by simp [MS, hy'], Finset.mem_filter.2 ⟨Finset.mem_univ _, hh⟩⟩
    have hMS : MS.card = popcount n S := by
      unfold popcount
      rw [← Finset.card_image_of_injective MS (f := fun y => idx (inputList y))
        (fun a b h => idx_inj_input a b h)]
      congr 1
      ext x
      simp only [MS, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range]
      constructor
      · rintro ⟨y, hy, rfl⟩; exact ⟨idx_lt_input y, hy⟩
      · rintro ⟨hx, hb⟩
        obtain ⟨y, rfl⟩ := idx_surj x hx
        exact ⟨y, hb, rfl⟩
    unfold dCard
    calc _ ≤ (NF.image (fun y => idx (inputList y))).card := by
            convert Finset.card_le_card hsub
      _ ≤ NF.card := Finset.card_image_le
      _ ≤ (MS.biUnion (fun y' => Finset.univ.filter (fun y : Input n => hamming y y' ≤ 1 / 16))).card :=
            Finset.card_le_card hNF
      _ ≤ ∑ y' ∈ MS, (Finset.univ.filter (fun y : Input n => hamming y y' ≤ 1 / 16)).card :=
            Finset.card_biUnion_le
      _ ≤ MS.card * 2 ^ (n / 2) := by
            have := Finset.sum_le_card_nsmul MS
              (fun y' => (Finset.univ.filter (fun y : Input n => hamming y y' ≤ 1 / 16)).card)
              (2 ^ (n / 2)) (fun y' _ => hball n hn y')
            simpa using this
      _ = capSize n := by rw [hMS, hS.1]; unfold setSize capSize; rw [pow_add]
  · intro x hx hbit
    obtain ⟨y, rfl⟩ := idx_surj x hx
    refine ⟨Py y, hPylt y hbit, ?_⟩
    rw [acceptCount_eq]
    exact (hT (.inl y)).1 hbit
lemma search_spec : ∃ N1 : ℕ, ∀ n, N1 ≤ n → ∃ S, search n = some S ∧ Test n S := by
  obtain ⟨N1, h⟩ := exists_test
  refine ⟨N1, fun n hn => ?_⟩
  obtain ⟨S0, hS0, hT0⟩ := h n hn
  cases hf : search n with
  | none =>
    unfold search at hf
    rw [List.find?_eq_none] at hf
    exact absurd (by simpa using hT0) (hf S0 (List.mem_range.2 hS0))
  | some S =>
    refine ⟨S, rfl, ?_⟩
    unfold search at hf
    simpa using List.find?_some hf
lemma mem_LH (n S : ℕ) (hS : search n = some S) (y : Input n) :
    inputList y ∈ LH ↔ bit S (idx (inputList y)) = 1 := by
  show alg (inputList y) = true ↔ _
  unfold alg
  have : (inputList y).length = n := by simp [inputList]
  simp only [this, hS, decide_eq_true_eq]
end IPPComplexities.Unconditional.Diag.Lower
namespace IPPComplexities.Unconditional.Diag
open Lower
theorem _root_.solution : ∀ (V : System) (q c : ℕ → ℕ), ValidAt LH (1/16) V → ResourceBounds V q c →
    ∃ (κ : ℝ) (N : ℕ), 0 < κ ∧ 2 ≤ N ∧ ∀ n : ℕ, N ≤ n →
      κ * ((n : ℝ) / Real.logb 2 (n : ℝ)) ≤ (q n + c n : ℕ) := by
  intro V q c hV hR
  obtain ⟨N0, hcore⟩ := core
  obtain ⟨N1, hsearch⟩ := search_spec
  refine ⟨1 / 16, max (max N0 N1) 2, by norm_num, le_max_right _ _, fun n hn => ?_⟩
  obtain ⟨S, hS, hT⟩ := hsearch n (by omega)
  have hmem := mem_LH n S hS
  have hqc : dep n < q n + c n := by
    by_contra hle
    push Not at hle
    apply hcore n (by omega) S hT (V n) (q n) (c n) (hR n) hle
    · intro y hy
      exact (hV.2 n y).1 ((hmem y).2 hy)
    · intro y hy P
      apply (hV.2 n y).2 _ P
      intro y' hy'
      exact hy y' ((hmem y').1 hy')
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast (show 2 ≤ n by omega)
  have hlog : 1 ≤ Real.logb 2 (n : ℝ) := by
    rw [← Real.logb_self_eq_one (b := 2) (by norm_num)]
    exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) hn2
  have h16 : (n : ℝ) ≤ 16 * ((q n + c n : ℕ) : ℝ) := by
    have : n ≤ 16 * (q n + c n) := by unfold dep at hqc; omega
    exact_mod_cast this
  have hpos : (0 : ℝ) ≤ n := by positivity
  calc 1 / 16 * ((n : ℝ) / Real.logb 2 (n : ℝ)) ≤ 1 / 16 * n := by
        gcongr
        exact div_le_self hpos hlog
    _ ≤ _ := by linarith
end IPPComplexities.Unconditional.Diag
