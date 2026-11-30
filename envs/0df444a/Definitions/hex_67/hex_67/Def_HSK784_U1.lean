-- Prove2me | Definitions.hex_67.hex_67.Def_HSK784_U1
-- name    : HSK784_U1
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-29T08:21:09.530711+00:00
-- url     : https://prove2.me/theorems/67673d72-7ee1-5cc6-adc4-3d6da776ffdc
-- title:
--   d-Hitting Set element kernel: proof library unit U1
-- statement:
--   Library unit `HSK784_U1` of the machine-checked proof of Theorem 1.1 of Sheng–Xiao, *A Near-Linear Element-Kernel for d-Hitting Set*: the pure kernelization function (core-rule kernel, greedy packing, two-level hashing, the CNF $\Phi_F$ and the variable-pair reduction), its correctness and size analysis (Lemmas 2.2, 2.4, 3.2, 4.2–4.5), its polynomial-time computability, and its implementation on the log-cost RAM with fair coins (structured-command compiler, bootstrap/preprocessing, multitape Turing machine simulator, output decoder). The unit consists of definitions and fully proved supporting lemmas; it states no open problems.
-- source:
--   Sheng–Xiao, A Near-Linear Element-Kernel for d-Hitting Set (STOC 2027 #784, mission resources), Theorem 1.1 and Sections 2-4

import Definitions.hex_a7.hex_8b.Def_HSK784_U0

section
open HSElemKernel
open scoped ENNReal
namespace HSK
namespace HashCount
open Finset
theorem getBits_succ (c : List Bool) (pos len : ℕ) :
    getBits c pos (len + 1) = getBits c pos len + (c.getD (pos + len) false).toNat * 2 ^ len := by
  unfold getBits
  rw [List.range_succ, List.map_append, List.sum_append]
  simp
theorem getBits_lt (c : List Bool) (pos len : ℕ) : getBits c pos len < 2 ^ len := by
  induction len with
  | zero => simp [getBits]
  | succ n ih =>
    rw [getBits_succ, pow_succ]
    cases (c.getD (pos + n) false) <;> simp <;> omega
theorem getBits_testBit (c : List Bool) (pos : ℕ) : ∀ (len i : ℕ), i < len →
    (getBits c pos len).testBit i = c.getD (pos + i) false := by
  intro len
  induction len with
  | zero => intro i hi; omega
  | succ n ih =>
    intro i hi
    rw [getBits_succ]
    have hlt := getBits_lt c pos n
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h | h
    · cases hb : c.getD (pos + n) false
      · simp [ih i h]
      · simp only [Bool.toNat_true, one_mul]
        rw [add_comm, Nat.testBit_two_pow_add_gt h, ih i h]
    · subst h
      cases hb : c.getD (pos + i) false
      · simp [Nat.testBit_eq_false_of_lt hlt]
      · simp only [Bool.toNat_true, one_mul]
        rw [add_comm, Nat.testBit_two_pow_add_eq, Nat.testBit_eq_false_of_lt hlt]
        rfl
theorem getD_ofFn {R : ℕ} (w : Fin R → Bool) (i : ℕ) (hi : i < R) :
    (List.ofFn w).getD i false = w ⟨i, hi⟩ := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn]
  simp [hi]
theorem pow_le_three_pow_fact (j : ℕ) : j ^ j ≤ 3 ^ j * j.factorial := by
  have h1 := Real.pow_div_factorial_le_exp (j : ℝ) (Nat.cast_nonneg j) j
  have h2 : Real.exp (j : ℝ) ≤ (3 : ℝ) ^ j := by
    rw [show (j : ℝ) = j * 1 by ring, Real.exp_nat_mul]
    apply pow_le_pow_left₀ (Real.exp_pos 1).le
    have := Real.exp_one_lt_d9
    linarith
  have hf : (0 : ℝ) < j.factorial := by exact_mod_cast Nat.factorial_pos j
  rw [div_le_iff₀ hf] at h1
  have : ((j ^ j : ℕ) : ℝ) ≤ ((3 ^ j * j.factorial : ℕ) : ℝ) := by
    push_cast
    nlinarith
  exact_mod_cast this
theorem fact_bound (l : ℕ) (hl : 1 ≤ l) :
    8 * 2 ^ l * l ^ (8 * l + 1) ≤ (8 * l + 1).factorial := by
  set j := 8 * l + 1
  have h1 := pow_le_three_pow_fact j
  have h2 : (6 * l) ^ j ≤ j ^ j := Nat.pow_le_pow_left (by omega) j
  have h3 : 8 * 2 ^ l ≤ 2 ^ j := by
    rw [show j = (l + 3) + (7 * l - 2) by omega, pow_add, pow_add]
    have := Nat.one_le_two_pow (n := 7 * l - 2)
    have h8 : (2 : ℕ) ^ 3 = 8 := by norm_num
    rw [h8]
    calc 8 * 2 ^ l = 2 ^ l * 8 * 1 := by ring
      _ ≤ 2 ^ l * 8 * 2 ^ (7 * l - 2) := Nat.mul_le_mul_left _ this
  have h4 : 3 ^ j * (8 * 2 ^ l * l ^ j) ≤ 3 ^ j * j.factorial := by
    calc 3 ^ j * (8 * 2 ^ l * l ^ j) ≤ 3 ^ j * (2 ^ j * l ^ j) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ h3)
      _ = (6 * l) ^ j := by rw [show 6 * l = 3 * 2 * l by ring, mul_pow, mul_pow]; ring
      _ ≤ _ := h2.trans h1
  exact Nat.le_of_mul_le_mul_left h4 (by positivity)
theorem first_level (s B l : ℕ) (hl : 1 ≤ l) (hsB : s < B * l) (hBl : B ≤ 2 ^ l) :
    8 * (B * s.choose (8 * l + 1) * B ^ (s - (8 * l + 1))) ≤ B ^ s := by
  set j := 8 * l + 1
  by_cases hs : s < j
  · rw [Nat.choose_eq_zero_of_lt hs]; simp
  push Not at hs
  have hBs : B ^ s = B ^ j * B ^ (s - j) := by rw [← pow_add]; congr 1; omega
  rw [hBs]
  have key : 8 * B * s.choose j ≤ B ^ j := by
    have hd : s.choose j * j.factorial ≤ s ^ j := by
      rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
      exact Nat.descFactorial_le_pow s j
    have hsj : s ^ j ≤ B ^ j * l ^ j := by
      rw [← mul_pow]; exact Nat.pow_le_pow_left hsB.le j
    have hf := fact_bound l hl
    have : (8 * B * s.choose j) * j.factorial ≤ B ^ j * j.factorial := by
      calc (8 * B * s.choose j) * j.factorial = 8 * B * (s.choose j * j.factorial) := by ring
        _ ≤ 8 * B * (B ^ j * l ^ j) := Nat.mul_le_mul_left _ (hd.trans hsj)
        _ = B ^ j * (8 * B * l ^ j) := by ring
        _ ≤ B ^ j * (8 * 2 ^ l * l ^ j) := by
            apply Nat.mul_le_mul_left; apply Nat.mul_le_mul_right; omega
        _ ≤ B ^ j * j.factorial := Nat.mul_le_mul_left _ hf
    exact Nat.le_of_mul_le_mul_right this (Nat.factorial_pos j)
  calc 8 * (B * s.choose j * B ^ (s - j)) = (8 * B * s.choose j) * B ^ (s - j) := by ring
    _ ≤ B ^ j * B ^ (s - j) := Nat.mul_le_mul_right _ key
theorem second_level (l Q : ℕ) (hQ : 256 * l ^ 2 < Q) : 8 * (8 * l).choose 2 ≤ Q := by
  rw [Nat.choose_two_right]
  have h1 : 2 * (8 * l * (8 * l - 1) / 2) ≤ 8 * l * (8 * l - 1) := Nat.mul_div_le _ _
  have h2 : 8 * l * (8 * l - 1) ≤ 64 * l ^ 2 := by
    have : 8 * l - 1 ≤ 8 * l := Nat.sub_le _ _
    nlinarith
  omega
def hP (k : ℕ) (T : Finset ℕ) {R : ℕ} (w : Fin R → Bool) : {x // x ∈ T} → Fin (BB k) :=
  fun v => ⟨hsh (List.ofFn w) k v.1, by unfold BB hsh; exact getBits_lt _ _ _⟩
def gP (k : ℕ) (T : Finset ℕ) {R : ℕ} (w : Fin R → Bool) :
    {x // x ∈ T} → Fin (tt k) → Fin (QQ k) :=
  fun v r => ⟨gsh (List.ofFn w) k r.1 v.1, by unfold QQ gsh; exact getBits_lt _ _ _⟩
theorem sep_of_good (k : ℕ) (T : Finset ℕ) {R : ℕ} (w : Fin R → Bool)
    (hg : ∀ c, ∃ r, Set.InjOn (fun v => gP k T w v r) {v | hP k T w v = c}) :
    Sep (List.ofFn w) k T := by
  classical
  let σ : ℕ → ℕ := fun c => if hc : c < BB k then (Classical.choose (hg ⟨c, hc⟩)).1 else 0
  refine ⟨σ, fun c => ?_, ?_⟩
  · simp only [σ]
    split_ifs with hc
    · exact (Classical.choose (hg ⟨c, hc⟩)).2
    · unfold tt; omega
  · intro a ha b hb heq
    simp only [Prod.mk.injEq] at heq
    obtain ⟨h1, h2⟩ := heq
    have hc : hsh (List.ofFn w) k a < BB k := (hP k T w ⟨a, ha⟩).2
    have hspec := Classical.choose_spec (hg ⟨hsh (List.ofFn w) k a, hc⟩)
    have hσa : σ (hsh (List.ofFn w) k a) = (Classical.choose (hg ⟨hsh (List.ofFn w) k a, hc⟩)).1 := by
      simp only [σ, dif_pos hc]
    have hσb : σ (hsh (List.ofFn w) k b) = (Classical.choose (hg ⟨hsh (List.ofFn w) k a, hc⟩)).1 := by
      rw [← h1]; exact hσa
    rw [hσa] at h2
    rw [hσb] at h2
    have := hspec (x₁ := ⟨a, ha⟩) (x₂ := ⟨b, hb⟩) (by simp [hP]) (by simp [hP, h1]) (by
      simp only [gP]; exact Fin.ext h2)
    exact congrArg Subtype.val this
theorem pos_lt (k : ℕ) (T : Finset ℕ) (R : ℕ) (hR : ∀ v ∈ T, (v + 1) * wd k ≤ R)
    (p : {x // x ∈ T} × Fin (wd k)) : p.1.1 * wd k + p.2.1 < R := by
  have h := hR _ p.1.2
  have := p.2.2
  rw [add_mul, one_mul] at h
  omega
def posF (k : ℕ) (T : Finset ℕ) (R : ℕ) (hR : ∀ v ∈ T, (v + 1) * wd k ≤ R)
    (p : {x // x ∈ T} × Fin (wd k)) : Fin R :=
  ⟨p.1.1 * wd k + p.2.1, pos_lt k T R hR p⟩
theorem posF_inj (k : ℕ) (T : Finset ℕ) (R : ℕ) (hR : ∀ v ∈ T, (v + 1) * wd k ≤ R) :
    Function.Injective (posF k T R hR) := by
  rintro ⟨⟨v, hv⟩, ⟨j, hj⟩⟩ ⟨⟨v', hv'⟩, ⟨j', hj'⟩⟩ he
  simp only [posF, Fin.mk.injEq] at he
  have hW : 0 < wd k := by omega
  have e1 : (wd k * v + j) / wd k = (wd k * v' + j') / wd k := by
    rw [mul_comm (wd k) v, mul_comm (wd k) v', he]
  have e2 : (wd k * v + j) % wd k = (wd k * v' + j') % wd k := by
    rw [mul_comm (wd k) v, mul_comm (wd k) v', he]
  rw [Nat.mul_add_div hW, Nat.mul_add_div hW, Nat.div_eq_of_lt hj, Nat.div_eq_of_lt hj'] at e1
  rw [Nat.mul_add_mod, Nat.mul_add_mod, Nat.mod_eq_of_lt hj, Nat.mod_eq_of_lt hj'] at e2
  subst e2
  simp only [add_zero] at e1
  subst e1
  rfl
theorem agree (k : ℕ) (T : Finset ℕ) (R : ℕ) (hR : ∀ v ∈ T, (v + 1) * wd k ≤ R)
    (w w₀ : Fin R → Bool) (hh : hP k T w = hP k T w₀) (hg : gP k T w = gP k T w₀)
    (p : {x // x ∈ T} × Fin (wd k)) : w (posF k T R hR p) = w₀ (posF k T R hR p) := by
  obtain ⟨⟨v, hv⟩, ⟨j, hj⟩⟩ := p
  have hlt := pos_lt k T R hR (⟨v, hv⟩, ⟨j, hj⟩)
  simp only at hlt
  simp only [posF]
  rw [← getD_ofFn w _ hlt, ← getD_ofFn w₀ _ hlt]
  by_cases hjb : j < b1 k
  · have e := congrArg (fun f => (f ⟨v, hv⟩).1) hh
    simp only [hP, hsh] at e
    rw [← getBits_testBit _ _ _ _ hjb, ← getBits_testBit _ _ _ _ hjb, e]
  · push Not at hjb
    have hjt : j - b1 k < tt k * qq k := by unfold wd at hj; omega
    have hq : 0 < qq k := by
      rcases Nat.eq_zero_or_pos (qq k) with h | h
      · rw [h, mul_zero] at hjt; omega
      · exact h
    have hr : (j - b1 k) / qq k < tt k := (Nat.div_lt_iff_lt_mul hq).2 hjt
    have hi : (j - b1 k) % qq k < qq k := Nat.mod_lt _ hq
    have hpos : v * wd k + b1 k + (j - b1 k) / qq k * qq k + (j - b1 k) % qq k = v * wd k + j := by
      have := Nat.div_add_mod' (j - b1 k) (qq k)
      omega
    have e := congrArg (fun f => (f ⟨v, hv⟩ ⟨(j - b1 k) / qq k, hr⟩).1) hg
    simp only [gP, gsh] at e
    rw [← hpos, ← getBits_testBit _ _ _ _ hi, ← getBits_testBit _ _ _ _ hi, e]
open Classical in
theorem fiber_le (k : ℕ) (T : Finset ℕ) (R : ℕ) (hR : ∀ v ∈ T, (v + 1) * wd k ≤ R)
    (w₀ : Fin R → Bool) :
    (univ.filter fun w : Fin R → Bool => hP k T w = hP k T w₀ ∧ gP k T w = gP k T w₀).card ≤
      2 ^ (R - T.card * wd k) := by
  have hP' : ((univ : Finset ({x // x ∈ T} × Fin (wd k))).image (posF k T R hR)).card =
      T.card * wd k := by
    rw [card_image_of_injective _ (posF_inj k T R hR), card_univ, Fintype.card_prod,
      Fintype.card_coe, Fintype.card_fin]
  calc _ ≤ (univ.filter fun w : Fin R → Bool =>
        ∀ i ∈ (univ : Finset ({x // x ∈ T} × Fin (wd k))).image (posF k T R hR), w i = w₀ i).card := by
        apply card_le_card
        intro w hw
        simp only [mem_filter, mem_univ, true_and, mem_image] at hw ⊢
        rintro i ⟨p, -, rfl⟩
        exact agree k T R hR w w₀ hw.1 hw.2 p
    _ = 2 ^ (R - T.card * wd k) := by
        have := HBox.card_fix (S := Fin R) (α := Bool)
          ((univ : Finset ({x // x ∈ T} × Fin (wd k))).image (posF k T R hR)) w₀
        rw [hP', Fintype.card_bool, Fintype.card_fin] at this
        convert this
theorem card_le_R (k : ℕ) (T : Finset ℕ) (R : ℕ) (hR : ∀ v ∈ T, (v + 1) * wd k ≤ R) :
    T.card * wd k ≤ R := by
  have := card_le_univ ((univ : Finset ({x // x ∈ T} × Fin (wd k))).image (posF k T R hR))
  rwa [card_image_of_injective _ (posF_inj k T R hR), card_univ, Fintype.card_prod,
      Fintype.card_coe, Fintype.card_fin, Fintype.card_fin] at this
end HashCount
open HashCount Finset in
open Classical in
theorem hash_count (k : ℕ) (T : Finset ℕ) (hT : T.card ≤ k) (R : ℕ)
    (hR : ∀ v ∈ T, (v + 1) * wd k ≤ R) :
    3 * 2 ^ R ≤ 4 * (Finset.univ.filter fun w : Fin R → Bool => Sep (List.ofFn w) k T).card := by
  have hl : 1 ≤ lam k := Nat.size_pos.2 (by omega)
  have hB : 0 < BB k := by unfold BB; positivity
  have hsB : Fintype.card {x // x ∈ T} < BB k * lam k := by
    rw [Fintype.card_coe]
    have h1 := Nat.lt_div_mul_add (a := k) hl
    have h2 : k / lam k < BB k := Nat.lt_size_self _
    have h3 : (k / lam k + 1) * lam k ≤ BB k * lam k := Nat.mul_le_mul_right _ h2
    rw [add_mul, one_mul] at h3
    omega
  have hBl : BB k ≤ 2 ^ lam k := by
    unfold BB b1
    exact Nat.pow_le_pow_right (by norm_num) (Nat.size_le_size (le_trans (Nat.div_le_self _ _)
      (by omega)))
  have hQ : 8 * (8 * lam k).choose 2 ≤ QQ k := second_level (lam k) (QQ k) (Nat.lt_size_self _)
  have h8 : 8 * BB k ≤ 8 ^ tt k := by
    unfold BB tt
    rw [pow_succ, mul_comm (8 ^ b1 k)]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by norm_num) _)
  have ha := first_level (Fintype.card {x // x ∈ T}) (BB k) (lam k) hl hsB hBl
  have hbox := HBox.box_bad (S := {x // x ∈ T}) (B := BB k) (t := tt k) (Q := QQ k)
    (cap := 8 * lam k) hB ha hQ h8
  have hboxeq : BB k ^ Fintype.card {x // x ∈ T} * QQ k ^ (Fintype.card {x // x ∈ T} * tt k) =
      2 ^ (T.card * wd k) := by
    rw [Fintype.card_coe]
    unfold BB QQ wd
    rw [← pow_mul, ← pow_mul, ← pow_add]
    congr 1
    ring
  rw [hboxeq] at hbox
  set BadY := (univ.filter fun y : ({x // x ∈ T} → Fin (BB k)) × ({x // x ∈ T} → Fin (tt k) → Fin (QQ k)) =>
      ¬ ∀ c, ∃ r, Set.InjOn (fun v => y.2 v r) {v | y.1 v = c}) with hBadY
  set Φ : (Fin R → Bool) → ({x // x ∈ T} → Fin (BB k)) × ({x // x ∈ T} → Fin (tt k) → Fin (QQ k)) :=
    fun w => (hP k T w, gP k T w) with hΦ
  have hbox' : 4 * BadY.card ≤ 2 ^ (T.card * wd k) := by
    rw [hBadY]; convert hbox
  have hbad : (univ.filter fun w : Fin R → Bool => ¬ Sep (List.ofFn w) k T).card ≤
      2 ^ (R - T.card * wd k) * BadY.card := by
    refine (card_le_mul_card_image (f := Φ) _ (2 ^ (R - T.card * wd k)) ?_).trans
      (Nat.mul_le_mul_left _ (card_le_card ?_))
    · intro b hb
      obtain ⟨w₀, -, rfl⟩ := mem_image.1 hb
      refine le_trans (card_le_card ?_) (fiber_le k T R hR w₀)
      intro w hw
      simp only [mem_filter, mem_univ, true_and, hΦ, Prod.mk.injEq] at hw ⊢
      exact hw.2
    · intro y hy
      obtain ⟨w, hw, rfl⟩ := mem_image.1 hy
      simp only [mem_filter, mem_univ, true_and] at hw
      simp only [hBadY, mem_filter, mem_univ, true_and, hΦ]
      intro hg
      exact hw (sep_of_good k T w hg)
  have hsum := Finset.card_filter_add_card_filter_not (s := (univ : Finset (Fin R → Bool)))
    (fun w => Sep (List.ofFn w) k T)
  rw [card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at hsum
  have hRle := card_le_R k T R hR
  have h4 : 4 * (univ.filter fun w : Fin R → Bool => ¬ Sep (List.ofFn w) k T).card ≤ 2 ^ R := by
    calc 4 * _ ≤ 4 * (2 ^ (R - T.card * wd k) * BadY.card) := Nat.mul_le_mul_left _ hbad
      _ = 2 ^ (R - T.card * wd k) * (4 * BadY.card) := by ring
      _ ≤ 2 ^ (R - T.card * wd k) * 2 ^ (T.card * wd k) := Nat.mul_le_mul_left _ hbox'
      _ = 2 ^ R := by rw [← pow_add]; congr 1; omega
  omega
end HSK

end


