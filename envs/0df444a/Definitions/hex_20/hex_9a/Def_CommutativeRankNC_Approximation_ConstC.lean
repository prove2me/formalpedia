-- Prove2me | Definitions.hex_20.hex_9a.Def_CommutativeRankNC_Approximation_ConstC
-- name    : CommutativeRankNC_Approximation_ConstC
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T12:29:34.780716+00:00
-- url     : https://prove2.me/theorems/209ae27f-8bb4-55a6-9070-856dcde2623a
-- title:
--   Polynomial size bounds for the field and sign expressions
-- statement:
--   Value bounds for the index expressions of `ConstB`: for field size $q\le 2(N+2)$ and fixed $k$, all intermediate values are at most $(N+2)^{c}$ for an explicit constant $c$ (e.g. $c\ge 8k+8$ for the subset sign sums), as required by `BoundedBy`.
-- source:
--   Lakhani–Mukhopadhyay, Approximating commutative rank of matrix spaces in NC, Section 5.3 (circuit implementation, pp. 23–24); infrastructure for the uniform-circuit construction behind Theorem 1.1

import Definitions.hex_9c.hex_f8.Def_CommutativeRankNC_Approximation_ConstB
section
namespace CommutativeRankNC.Approximation
namespace UC
namespace CE
theorem mul_bit_le (y z K : ℕ) (h : y ≤ K) : y * (z % 2) ≤ K := by
  have : z % 2 ≤ 1 := by omega
  calc y * (z % 2) ≤ y * 1 := Nat.mul_le_mul_left _ this
    _ ≤ K := by omega
theorem bit_mul_le (y z K : ℕ) (h : y ≤ K) : z % 2 * y ≤ K := by
  rw [mul_comm]; exact mul_bit_le y z K h
theorem ite_le {p : Prop} [Decidable p] {a b K : ℕ} (ha : a ≤ K) (hb : b ≤ K) :
    (if p then a else b) ≤ K := by
  split <;> assumption
theorem accAt_inv (N : ℕ) (σ : List ℕ) (f : E) (x0 n : ℕ) (I : ℕ → ℕ → Prop) (h0 : I 0 x0)
    (hs : ∀ j a, j < n → I j a → I (j + 1) (f.eval N (a :: j :: σ))) :
    ∀ j ≤ n, I j (accAt N σ f x0 j) := by
  intro j hj
  induction j with
  | zero => exact h0
  | succ j ih => rw [accAt_succ]; exact hs j _ (by omega) (ih (by omega))
theorem maxv_iter_inv (N : ℕ) (σ : List ℕ) (n f x : E) (K : ℕ) (I : ℕ → ℕ → Prop)
    (h0 : I 0 (x.eval N σ))
    (hs : ∀ j a, j < n.eval N σ → I j a → I (j + 1) (f.eval N (a :: j :: σ)))
    (hn : n.maxv N σ ≤ K) (hx : x.maxv N σ ≤ K)
    (hf : ∀ j a, j < n.eval N σ → I j a → f.maxv N (a :: j :: σ) ≤ K) :
    (E.iter n f x).maxv N σ ≤ K :=
  maxv_iter_le N σ n f x K hn hx (fun j hj => hf j _ hj (accAt_inv N σ f _ _ I h0 hs j hj.le))
theorem two_pow_clog_le (x : ℕ) : 2 ^ Nat.clog 2 x ≤ 2 * x + 1 := by
  rcases Nat.lt_or_ge 1 x with hx | hx
  · have h := Nat.pow_pred_clog_lt_self (by norm_num : 1 < 2) hx
    have hp := Nat.clog_pos (by norm_num : 1 < 2) hx
    obtain ⟨c, hc⟩ : ∃ c, Nat.clog 2 x = c + 1 := ⟨Nat.clog 2 x - 1, by omega⟩
    rw [hc] at h ⊢
    simp only [Nat.pred_succ] at h
    rw [pow_succ]; omega
  · have : Nat.clog 2 x = 0 := Nat.le_zero.1 (Nat.clog_le_of_le_pow (by simpa using hx))
    rw [this]; omega
section
variable (N : ℕ) (σ : List ℕ)
theorem maxv_xorE (L a b : E) (K : ℕ) (hL : L.maxv N σ ≤ K) (ha : a.maxv N σ ≤ K)
    (hb : b.maxv N σ ≤ K) (hK : 2 * 2 ^ L.eval N σ ≤ K) : (xorE L a b).maxv N σ ≤ K := by
  refine maxv_iter_inv N σ _ _ _ K (fun j acc => acc < 2 ^ j)
    (by show (0 : ℕ) < 2 ^ 0; norm_num) ?_ hL (Nat.zero_le K) ?_
  · intro j acc hj hacc
    simp only [E.eval, eval_bitE, eval_sh, List.getD_cons_zero, List.getD_cons_succ]
    have := mul_bit_le (2 ^ j) (a.eval N σ / 2 ^ j % 2 + b.eval N σ / 2 ^ j % 2) (2 ^ j) le_rfl
    rw [pow_succ]; omega
  · intro j acc hj hacc
    have h1 : 2 ^ j ≤ 2 ^ L.eval N σ := Nat.pow_le_pow_right (by norm_num) hj.le
    have h2 : j < 2 ^ j := Nat.lt_two_pow_self
    have h3 := mul_bit_le (2 ^ j) (a.eval N σ / 2 ^ j % 2 + b.eval N σ / 2 ^ j % 2) (2 ^ j) le_rfl
    simp only [E.maxv, E.eval, bitE, maxv_sh, eval_sh, List.getD_cons_zero, List.getD_cons_succ,
      max_le_iff]
    repeat' apply And.intro
    all_goals first | assumption | omega
theorem clmulN_lt (j L2 a b : ℕ) : CN.clmulN j L2 a b < 2 ^ L2 := by
  cases j with
  | zero => simp [CN.clmulN]
  | succ j =>
    rw [CN.clmulN, List.range_succ, List.foldl_append]
    exact CN.xorN_lt _ _ _
theorem maxv_clmulE (L L2 a b : E) (K : ℕ) (hL : L.maxv N σ ≤ K) (hL2 : L2.maxv N σ ≤ K)
    (ha : a.maxv N σ ≤ K) (hb : b.maxv N σ ≤ K) (hK : 2 * 2 ^ L2.eval N σ ≤ K)
    (hK' : 2 * 2 ^ L.eval N σ ≤ K) (hab : a.eval N σ * 2 ^ L.eval N σ ≤ K) :
    (clmulE L L2 a b).maxv N σ ≤ K := by
  refine maxv_iter_inv N σ _ _ _ K (fun _ acc => acc < 2 ^ L2.eval N σ)
    (by show (0 : ℕ) < _; positivity) ?_ hL (Nat.zero_le K) ?_
  · intro j acc _ _
    simp only [eval_xorE, eval_sh]
    exact CN.xorN_lt _ _ _
  · intro j acc hj hacc
    have h1 : 2 ^ j ≤ 2 ^ L.eval N σ := Nat.pow_le_pow_right (by norm_num) hj.le
    have h2 : j < 2 ^ j := Nat.lt_two_pow_self
    have h4 : a.eval N σ * 2 ^ j ≤ K :=
      le_trans (Nat.mul_le_mul_left _ h1) hab
    have h5 := bit_mul_le (a.eval N σ * 2 ^ j) (b.eval N σ / 2 ^ j) K h4
    apply maxv_xorE
    · simp only [maxv_sh]; exact hL2
    · show acc ≤ K; omega
    · simp only [E.maxv, E.eval, bitE, maxv_sh, eval_sh, List.getD_cons_zero, List.getD_cons_succ,
        max_le_iff]
      repeat' apply And.intro
      all_goals first | assumption | omega
    · simp only [eval_sh]; exact hK
theorem maxv_pmodE (L d p f : E) (K : ℕ) (hL : L.maxv N σ ≤ K) (hd : d.maxv N σ ≤ K)
    (hp : p.maxv N σ ≤ K) (hf : f.maxv N σ ≤ K) (hfd : f.eval N σ < 2 ^ (d.eval N σ + 1))
    (hK : 2 * 2 ^ L.eval N σ ≤ K) : (pmodE L d p f).maxv N σ ≤ K := by
  have hpK : p.eval N σ ≤ K := le_trans (eval_le_maxv N p σ) hp
  refine maxv_iter_inv N σ _ _ _ K (fun _ acc => acc ≤ K)
    hpK ?_ (by simp only [E.maxv]; omega) hp ?_
  · intro j acc _ _
    simp only [eval_eqE, eval_xorE, eval_bitE, eval_sh, E.eval, List.getD_cons_zero,
      List.getD_cons_succ]
    split_ifs
    · have := CN.xorN_lt (L.eval N σ) acc (f.eval N σ * 2 ^ (L.eval N σ - 1 - j - d.eval N σ))
      omega
    · assumption
  · intro j acc hj hacc
    simp only [E.eval] at hj
    have e1 : 2 ^ (L.eval N σ - 1 - j) ≤ 2 ^ L.eval N σ := Nat.pow_le_pow_right (by norm_num) (by omega)
    have e2 : f.eval N σ * 2 ^ (L.eval N σ - 1 - j - d.eval N σ) ≤ 2 ^ L.eval N σ := by
      calc f.eval N σ * 2 ^ (L.eval N σ - 1 - j - d.eval N σ)
          ≤ 2 ^ (d.eval N σ + 1) * 2 ^ (L.eval N σ - 1 - j - d.eval N σ) :=
            Nat.mul_le_mul_right _ hfd.le
        _ = 2 ^ (L.eval N σ - j) := by rw [← pow_add]; congr 1; omega
        _ ≤ 2 ^ L.eval N σ := Nat.pow_le_pow_right (by norm_num) (by omega)
    have e3 : L.eval N σ ≤ K := le_trans (eval_le_maxv N L σ) hL
    have e4 : d.eval N σ ≤ K := le_trans (eval_le_maxv N d σ) hd
    have e5 : L.eval N σ - 1 - j < 2 ^ (L.eval N σ - 1 - j) := Nat.lt_two_pow_self
    have e6 : L.eval N σ - 1 - j - d.eval N σ < 2 ^ (L.eval N σ - 1 - j - d.eval N σ) :=
      Nat.lt_two_pow_self
    have e7 : 2 ^ (L.eval N σ - 1 - j - d.eval N σ) ≤ 2 ^ L.eval N σ :=
      Nat.pow_le_pow_right (by norm_num) (by omega)
    simp only [eqE, bitE, E.maxv, E.eval, maxv_sh, eval_sh, List.getD_cons_zero,
      List.getD_cons_succ, max_le_iff]
    repeat' apply And.intro
    all_goals first | assumption | omega | skip
    apply maxv_xorE
    · simp only [maxv_sh]; exact hL
    · show acc ≤ K; exact hacc
    · simp only [E.maxv, E.eval, maxv_sh, eval_sh, List.getD_cons_zero, List.getD_cons_succ,
        max_le_iff]
      repeat' apply And.intro
      all_goals first | assumption | omega
    · simp only [eval_sh]; exact hK
theorem maxv_clogE (x : E) (K : ℕ) (hx : x.maxv N σ ≤ K) (hK : 2 * x.eval N σ + 2 ≤ K) :
    (clogE x).maxv N σ ≤ K := by
  have hc := two_pow_clog_le (x.eval N σ)
  have hcx : Nat.clog 2 (x.eval N σ) ≤ x.eval N σ := Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le
  refine maxv_iter_inv N σ _ _ _ K (fun _ acc => acc ≤ Nat.clog 2 (x.eval N σ))
    (Nat.zero_le _) ?_ hx (Nat.zero_le K) ?_
  · intro j acc _ hacc
    simp only [E.eval, eval_sh, List.getD_cons_zero]
    split_ifs with h
    · exact (Nat.lt_clog_iff_pow_lt (by norm_num)).2 h
    · exact hacc
  · intro j acc _ hacc
    have e1 : 2 ^ acc ≤ 2 ^ Nat.clog 2 (x.eval N σ) := Nat.pow_le_pow_right (by norm_num) hacc
    have e2 : acc < 2 ^ acc := Nat.lt_two_pow_self
    simp only [E.maxv, E.eval, maxv_sh, eval_sh, List.getD_cons_zero, max_le_iff]
    repeat' apply And.intro
    all_goals first | assumption | omega
end
theorem max_le_fieldCard (m : ℕ) : max 2 m ≤ fieldCard m := Nat.le_pow_clog (by norm_num) _
theorem two_le_fieldCard (m : ℕ) : 2 ≤ fieldCard m := le_trans (le_max_left _ _) (max_le_fieldCard m)
theorem fieldDegree_lt (m : ℕ) : fieldDegree m < fieldCard m := Nat.lt_two_pow_self
theorem fieldCard_eq' (m : ℕ) : fieldCard m = 2 ^ fieldDegree m := rfl
theorem fK_facts {q K : ℕ} (hq : 2 ≤ q) (hK : 4 * q ^ 2 ≤ K) :
    2 * q + 2 ≤ K ∧ 2 * q ^ 2 ≤ K ∧ q ≤ K ∧ q * q = q ^ 2 :=
  ⟨by nlinarith, by nlinarith, by nlinarith, (sq q).symm⟩
section
variable (N : ℕ) (σ : List ℕ)
theorem maxv_rE (m : E) (K : ℕ) (hm : m.maxv N σ ≤ K) (hK : 2 * fieldCard (m.eval N σ) + 2 ≤ K) :
    (rE m).maxv N σ ≤ K := by
  have h1 := max_le_fieldCard (m.eval N σ)
  have h2 := le_trans (eval_le_maxv N m σ) hm
  apply maxv_clogE
  · simp only [maxE, E.maxv, max_le_iff]
    refine ⟨⟨?_, hm⟩, hm, ?_⟩ <;> omega
  · rw [eval_maxE]; simp only [E.eval]; omega
theorem maxv_qE (m : E) (K : ℕ) (hm : m.maxv N σ ≤ K) (hK : 2 * fieldCard (m.eval N σ) + 2 ≤ K) :
    (qE m).maxv N σ ≤ K := by
  show max (2 ^ (rE m).eval N σ) ((rE m).maxv N σ) ≤ K
  rw [eval_rE]
  exact max_le (by rw [← fieldCard_eq']; omega) (maxv_rE N σ m K hm hK)
theorem maxv_allE (n t : E) (K : ℕ) (hn : n.maxv N σ ≤ K) (hK : 1 ≤ K)
    (ht : ∀ a j, a ≤ 1 → j < n.eval N σ → t.maxv N (a :: j :: σ) ≤ K) :
    (allE n t).maxv N σ ≤ K := by
  refine maxv_iter_inv N σ _ _ _ K (fun _ acc => acc ≤ 1) (by show (1 : ℕ) ≤ 1; exact le_rfl)
    ?_ hn hK ?_
  · intro j acc _ _; simp only [E.eval, List.getD_cons_zero]
    exact ite_le (ite_le (by omega) (by omega)) (by omega)
  · intro j acc hj hacc
    have := ht acc j hacc hj
    simp only [E.maxv, E.eval, List.getD_cons_zero, max_le_iff]
    repeat' apply And.intro
    all_goals first | assumption | omega
theorem maxv_findE (n p : E) (K : ℕ) (hn : n.maxv N σ ≤ K) (hK : n.eval N σ + 1 ≤ K)
    (hp : ∀ a j, a ≤ n.eval N σ → j < n.eval N σ → p.maxv N (a :: j :: σ) ≤ K) :
    (findE n p).maxv N σ ≤ K := by
  show max (E.maxv N σ (E.iter _ _ _)) ((E.c 1).maxv N σ) ≤ K
  refine max_le ?_ (by show 1 ≤ K; omega)
  refine maxv_iter_inv N σ _ _ _ K (fun _ acc => acc ≤ n.eval N σ) (Nat.zero_le _) ?_ hn
    (Nat.zero_le K) ?_
  · intro j acc hj hacc
    simp only [E.eval, List.getD_cons_zero, List.getD_cons_succ]
    split_ifs <;> omega
  · intro j acc hj hacc
    have := hp acc j hacc hj
    simp only [E.maxv, E.eval, List.getD_cons_zero, List.getD_cons_succ, max_le_iff]
    repeat' apply And.intro
    all_goals first | assumption | omega
theorem maxv_passesE (r a : E) (K : ℕ) (hr : r.maxv N σ ≤ K) (ha : a.maxv N σ ≤ K)
    (hK : 2 ^ (2 * r.eval N σ + 2) ≤ K) : (passesE r a).maxv N σ ≤ K := by
  have hr' : r.eval N σ ≤ K := le_trans (eval_le_maxv N r σ) hr
  have ha' : a.eval N σ ≤ K := le_trans (eval_le_maxv N a σ) ha
  have e1 : 2 ^ (r.eval N σ + 2) ≤ K :=
    le_trans (Nat.pow_le_pow_right (by norm_num) (by omega)) hK
  have e3 : 2 ^ (r.eval N σ + 2) = 4 * 2 ^ r.eval N σ := by rw [pow_add]; ring
  have e3' : 2 ^ (r.eval N σ + 1) = 2 * 2 ^ r.eval N σ := by rw [pow_succ]; ring
  have e4 : r.eval N σ < 2 ^ r.eval N σ := Nat.lt_two_pow_self
  have ma : a.eval N σ % 2 ^ r.eval N σ < 2 ^ r.eval N σ := Nat.mod_lt _ (by positivity)
  apply maxv_allE
  · simp only [E.maxv, max_le_iff]; exact ⟨hr, by omega⟩
  · omega
  · intro acc j _ hj
    simp only [E.eval] at hj
    have f1 : 2 ^ (j + 1) ≤ 2 ^ r.eval N σ := Nat.pow_le_pow_right (by norm_num) (by omega)
    have f0 : j + 1 < 2 ^ (j + 1) := Nat.lt_two_pow_self
    have f2 : 2 ^ (j + 1 + 1) = 2 * 2 ^ (j + 1) := by rw [pow_succ]; ring
    apply maxv_allE
    · simp only [E.maxv, E.eval, List.getD_cons_zero, List.getD_cons_succ, max_le_iff]
      repeat' apply And.intro
      all_goals omega
    · omega
    · intro acc' b _ hb
      simp only [E.eval, List.getD_cons_zero, List.getD_cons_succ] at hb
      have mb : b % 2 ^ (j + 1) < 2 ^ (j + 1) := Nat.mod_lt _ (by positivity)
      apply maxv_pmodE
      · simp only [E.maxv, E.eval, maxv_sh, eval_sh, max_le_iff]
        repeat' apply And.intro
        all_goals first | assumption | omega
      · simp only [E.maxv, E.eval, List.getD_cons_zero, List.getD_cons_succ, max_le_iff]
        repeat' apply And.intro
        all_goals omega
      · simp only [E.maxv, E.eval, maxv_sh, eval_sh, max_le_iff]
        repeat' apply And.intro
        all_goals first | assumption | omega
      · simp only [E.maxv, E.eval, List.getD_cons_zero, List.getD_cons_succ, max_le_iff]
        repeat' apply And.intro
        all_goals omega
      · simp only [E.eval, List.getD_cons_zero, List.getD_cons_succ]; omega
      · simp only [E.eval, eval_sh]; omega
theorem maxv_fieldPolynomialCodeE (m : E) (K : ℕ) (hm : m.maxv N σ ≤ K)
    (hK : 4 * fieldCard (m.eval N σ) ^ 2 ≤ K) : (fieldPolynomialCodeE m).maxv N σ ≤ K := by
  obtain ⟨k1, k2, k3, k4⟩ := fK_facts (two_le_fieldCard (m.eval N σ)) hK
  apply maxv_findE
  · exact maxv_qE N σ m K hm k1
  · rw [eval_qE]; omega
  · intro acc j _ hj
    rw [eval_qE] at hj
    apply maxv_passesE
    · simp only [maxv_sh]; exact maxv_rE N σ m K hm k1
    · show j ≤ K; omega
    · simp only [eval_sh, eval_rE]
      have : 2 ^ (2 * fieldDegree (m.eval N σ) + 2) = 4 * fieldCard (m.eval N σ) ^ 2 := by
        rw [fieldCard_eq']; ring
      omega
theorem maxv_fieldMulE (m a b : E) (K : ℕ) (hm : m.maxv N σ ≤ K) (ha : a.maxv N σ ≤ K)
    (hb : b.maxv N σ ≤ K) (hK : 4 * fieldCard (m.eval N σ) ^ 2 ≤ K) :
    (fieldMulE m a b).maxv N σ ≤ K := by
  have hq2 := two_le_fieldCard (m.eval N σ)
  obtain ⟨k1, k2, k3, k4⟩ := fK_facts hq2 hK
  have hrq := fieldDegree_lt (m.eval N σ)
  have hR := maxv_rE N σ m K hm k1
  have hQ := maxv_qE N σ m K hm k1
  have hF := maxv_fieldPolynomialCodeE N σ m K hm hK
  have h22 : 2 ^ (2 * fieldDegree (m.eval N σ)) = fieldCard (m.eval N σ) ^ 2 := by
    rw [fieldCard_eq', ← pow_mul, mul_comm]
  have h21 : 2 ^ (fieldDegree (m.eval N σ) + 1) = 2 * fieldCard (m.eval N σ) := by
    rw [fieldCard_eq', pow_succ]; ring
  have hqe := fieldCard_eq' (m.eval N σ)
  have qp : 0 < fieldCard (m.eval N σ) := by omega
  have ma : a.eval N σ % fieldCard (m.eval N σ) < fieldCard (m.eval N σ) := Nat.mod_lt _ qp
  have mf : fieldPolynomialCode (m.eval N σ) % fieldCard (m.eval N σ) < fieldCard (m.eval N σ) :=
    Nat.mod_lt _ qp
  have hab : a.eval N σ % fieldCard (m.eval N σ) * fieldCard (m.eval N σ) ≤
      fieldCard (m.eval N σ) * fieldCard (m.eval N σ) := Nat.mul_le_mul_right _ ma.le
  apply maxv_pmodE
  · simp only [E.maxv, E.eval, eval_rE, max_le_iff]
    refine ⟨by omega, by omega, hR⟩
  · exact hR
  · apply maxv_clmulE
    · exact hR
    · simp only [E.maxv, E.eval, eval_rE, max_le_iff]
      refine ⟨by omega, by omega, hR⟩
    · simp only [E.maxv, max_le_iff]; exact ⟨ha, hQ⟩
    · simp only [E.maxv, max_le_iff]; exact ⟨hb, hQ⟩
    · simp only [E.eval, eval_rE]; omega
    · simp only [eval_rE]; omega
    · simp only [E.eval, eval_qE, eval_rE]; rw [← hqe]; omega
  · simp only [E.maxv, E.eval, eval_qE, eval_fieldPolynomialCodeE, max_le_iff]
    refine ⟨by omega, hQ, hF, hQ⟩
  · simp only [E.eval, eval_qE, eval_fieldPolynomialCodeE, eval_rE]; omega
  · simp only [E.eval, eval_rE]; omega
theorem maxv_fieldAddE (m a b : E) (K : ℕ) (hm : m.maxv N σ ≤ K) (ha : a.maxv N σ ≤ K)
    (hb : b.maxv N σ ≤ K) (hK : 4 * fieldCard (m.eval N σ) ^ 2 ≤ K) :
    (fieldAddE m a b).maxv N σ ≤ K := by
  obtain ⟨k1, k2, k3, k4⟩ := fK_facts (two_le_fieldCard (m.eval N σ)) hK
  have hQ := maxv_qE N σ m K hm k1
  apply maxv_xorE
  · exact maxv_rE N σ m K hm k1
  · simp only [E.maxv, max_le_iff]; exact ⟨ha, hQ⟩
  · simp only [E.maxv, max_le_iff]; exact ⟨hb, hQ⟩
  · rw [eval_rE, ← fieldCard_eq']; omega
theorem maxv_fieldPowE (m a d : E) (K : ℕ) (hm : m.maxv N σ ≤ K) (ha : a.maxv N σ ≤ K)
    (hd : d.maxv N σ ≤ K) (hK : 4 * fieldCard (m.eval N σ) ^ 2 ≤ K) :
    (fieldPowE m a d).maxv N σ ≤ K := by
  have hq2 := two_le_fieldCard (m.eval N σ)
  obtain ⟨k1, k2, k3, k4⟩ := fK_facts hq2 hK
  refine maxv_iter_inv N σ _ _ _ K (fun _ acc => acc < fieldCard (m.eval N σ))
    (by show 1 < _; omega) ?_ hd (by show 1 ≤ K; omega) ?_
  · intro j acc _ _
    simp only [eval_fieldMulE, eval_sh]
    exact CN.fieldMul_lt _ _ _
  · intro j acc _ hacc
    apply maxv_fieldMulE
    · simp only [maxv_sh]; exact hm
    · simp only [maxv_sh]; exact ha
    · show acc ≤ K; omega
    · simp only [eval_sh]; exact hK
theorem maxv_fieldInvE (m a : E) (K : ℕ) (hm : m.maxv N σ ≤ K) (ha : a.maxv N σ ≤ K)
    (hK : 4 * fieldCard (m.eval N σ) ^ 2 ≤ K) : (fieldInvE m a).maxv N σ ≤ K := by
  obtain ⟨k1, k2, k3, k4⟩ := fK_facts (two_le_fieldCard (m.eval N σ)) hK
  apply maxv_findE
  · exact maxv_qE N σ m K hm k1
  · rw [eval_qE]; omega
  · intro acc j _ hj
    rw [eval_qE] at hj
    have := maxv_fieldMulE N (acc :: j :: σ) (sh m) (sh a) (.v 1) K (by simpa using hm)
      (by simpa using ha) (by show j ≤ K; omega) (by simpa using hK)
    simp only [eqE, E.maxv, max_le_iff]
    repeat' apply And.intro
    all_goals first | assumption | omega
theorem maxv_rawTraceE (m a : E) (K : ℕ) (hm : m.maxv N σ ≤ K) (ha : a.maxv N σ ≤ K)
    (hK : 4 * fieldCard (m.eval N σ) ^ 2 ≤ K) : (rawTraceE m a).maxv N σ ≤ K := by
  have hq2 := two_le_fieldCard (m.eval N σ)
  obtain ⟨k1, k2, k3, k4⟩ := fK_facts hq2 hK
  refine maxv_iter_inv N σ _ _ _ K (fun _ acc => acc < fieldCard (m.eval N σ))
    (by show 0 < _; omega) ?_ (maxv_rE N σ m K hm k1) (Nat.zero_le K) ?_
  · intro j acc _ _
    simp only [eval_fieldAddE, eval_sh]
    exact CN.fieldAdd_lt _ _ _
  · intro j acc hj hacc
    rw [eval_rE] at hj
    have f1 : 2 ^ j < fieldCard (m.eval N σ) := by
      rw [fieldCard_eq']; exact Nat.pow_lt_pow_right (by norm_num) hj
    have f2 : j < 2 ^ j := Nat.lt_two_pow_self
    apply maxv_fieldAddE
    · simp only [maxv_sh]; exact hm
    · show acc ≤ K; omega
    · apply maxv_fieldPowE
      · simp only [maxv_sh]; exact hm
      · simp only [maxv_sh]; exact ha
      · simp only [E.maxv, E.eval, List.getD_cons_zero, List.getD_cons_succ, max_le_iff]
        constructor <;> omega
      · simp only [eval_sh]; exact hK
    · simp only [eval_sh]; exact hK
theorem maxv_traceBitE (m a : E) (K : ℕ) (hm : m.maxv N σ ≤ K) (ha : a.maxv N σ ≤ K)
    (hK : 4 * fieldCard (m.eval N σ) ^ 2 ≤ K) : (traceBitE m a).maxv N σ ≤ K := by
  obtain ⟨k1, k2, k3, k4⟩ := fK_facts (two_le_fieldCard (m.eval N σ)) hK
  have := maxv_rawTraceE N σ m a K hm ha hK
  simp only [traceBitE, eqE, E.maxv, max_le_iff]
  repeat' apply And.intro
  all_goals first | assumption | omega
theorem maxv_seedEvaluationE (m t a i : E) (K : ℕ) (hm : m.maxv N σ ≤ K) (ht : t.maxv N σ ≤ K)
    (ha : a.maxv N σ ≤ K) (hi : i.maxv N σ ≤ K) (hK : 4 * fieldCard (m.eval N σ) ^ 2 ≤ K)
    (hqt : fieldCard (m.eval N σ) ^ t.eval N σ ≤ K) : (seedEvaluationE m t a i).maxv N σ ≤ K := by
  have hq2 := two_le_fieldCard (m.eval N σ)
  obtain ⟨k1, k2, k3, k4⟩ := fK_facts hq2 hK
  have ht' : t.eval N σ ≤ K := le_trans (eval_le_maxv N t σ) ht
  have ha' : a.eval N σ ≤ K := le_trans (eval_le_maxv N a σ) ha
  have qp : 0 < fieldCard (m.eval N σ) := by omega
  refine maxv_iter_inv N σ _ _ _ K (fun _ acc => acc < fieldCard (m.eval N σ))
    (by show 0 < _; omega) ?_ ht (Nat.zero_le K) ?_
  · intro j acc _ _
    simp only [eval_fieldAddE, eval_sh]
    exact CN.fieldAdd_lt _ _ _
  · intro j acc hj hacc
    have f1 : 2 ^ (fieldDegree (m.eval N σ) * j) ≤ K := by
      rw [← CN.fieldCard_pow]
      exact le_trans (Nat.pow_le_pow_right qp hj.le) hqt
    have f2 : fieldDegree (m.eval N σ) * j < 2 ^ (fieldDegree (m.eval N σ) * j) :=
      Nat.lt_two_pow_self
    have f3 : a.eval N σ / 2 ^ (fieldDegree (m.eval N σ) * j) ≤ a.eval N σ := Nat.div_le_self _ _
    have f4 : a.eval N σ / 2 ^ (fieldDegree (m.eval N σ) * j) % fieldCard (m.eval N σ) <
        fieldCard (m.eval N σ) := Nat.mod_lt _ qp
    have hQ := maxv_qE N (acc :: j :: σ) (sh m) K (by simpa using hm) (by simpa using k1)
    have hR := maxv_rE N (acc :: j :: σ) (sh m) K (by simpa using hm) (by simpa using k1)
    apply maxv_fieldAddE
    · simp only [maxv_sh]; exact hm
    · show acc ≤ K; omega
    · apply maxv_fieldMulE
      · simp only [maxv_sh]; exact hm
      · simp only [E.maxv, E.eval, maxv_sh, eval_sh, eval_rE, List.getD_cons_zero,
          List.getD_cons_succ, max_le_iff]
        refine ⟨⟨ha, ⟨by omega, ⟨by omega, hR, by omega⟩⟩⟩, hQ⟩
      · apply maxv_fieldPowE
        · simp only [maxv_sh]; exact hm
        · simp only [maxv_sh]; exact hi
        · show j ≤ K; omega
        · simp only [eval_sh]; exact hK
      · simp only [eval_sh]; exact hK
    · simp only [eval_sh]; exact hK
theorem maxv_signSeedE (m t a i : E) (K : ℕ) (hm : m.maxv N σ ≤ K) (ht : t.maxv N σ ≤ K)
    (ha : a.maxv N σ ≤ K) (hi : i.maxv N σ ≤ K) (hK : 4 * fieldCard (m.eval N σ) ^ 2 ≤ K)
    (hqt : fieldCard (m.eval N σ) ^ t.eval N σ ≤ K) : (signSeedE m t a i).maxv N σ ≤ K :=
  maxv_traceBitE N σ m _ K hm (maxv_seedEvaluationE N σ m t a i K hm ht ha hi hK hqt) hK
theorem maxv_subsetSignSumOffE (k : ℕ) (s tuple subset i : E) (K : ℕ) (hs : s.maxv N σ ≤ K)
    (htu : tuple.maxv N σ ≤ K) (hsub : subset.maxv N σ ≤ K) (hi : i.maxv N σ ≤ K)
    (hK : 4 * fieldCard (s.eval N σ) ^ 2 ≤ K) (hq4 : fieldCard (s.eval N σ) ^ 4 ≤ K)
    (hqk : fieldCard (s.eval N σ) ^ (4 * k) ≤ K) (hk : 2 * k + 4 ≤ K) (h2k : 2 ^ k ≤ K) :
    (subsetSignSumOffE k s tuple subset i).maxv N σ ≤ K := by
  have hq2 := two_le_fieldCard (s.eval N σ)
  obtain ⟨k1, k2, k3, k4⟩ := fK_facts hq2 hK
  have qp : 0 < fieldCard (s.eval N σ) := by omega
  have htu' : tuple.eval N σ ≤ K := le_trans (eval_le_maxv N tuple σ) htu
  have hsub' : subset.eval N σ ≤ K := le_trans (eval_le_maxv N subset σ) hsub
  refine maxv_iter_inv N σ _ _ _ K (fun j acc => acc ≤ 2 * j) (Nat.zero_le _) ?_
    (by show k ≤ K; omega) (Nat.zero_le K) ?_
  · intro j acc _ hacc
    simp only [E.eval, eval_eqE, List.getD_cons_zero]
    exact le_trans (Nat.add_le_add_left
      (ite_le (K := 2) (ite_le (K := 2) (by omega) (by omega)) (by omega)) _) (by omega)
  · intro j acc hj hacc
    simp only [E.eval] at hj
    have e4 : 2 ^ (4 * fieldDegree (s.eval N σ)) = fieldCard (s.eval N σ) ^ 4 := by
      rw [fieldCard_eq', ← pow_mul, mul_comm]
    have e5 : 2 ^ (4 * fieldDegree (s.eval N σ) * j) ≤ K := by
      rw [← CN.seedCard_pow, seedCard, ← pow_mul]
      exact le_trans (Nat.pow_le_pow_right qp (by omega)) hqk
    have e6 : 4 * fieldDegree (s.eval N σ) * j < 2 ^ (4 * fieldDegree (s.eval N σ) * j) :=
      Nat.lt_two_pow_self
    have e7 : 4 * fieldDegree (s.eval N σ) < 2 ^ (4 * fieldDegree (s.eval N σ)) :=
      Nat.lt_two_pow_self
    have e8 : 2 ^ j ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hj.le
    have e9 : j < 2 ^ j := Nat.lt_two_pow_self
    have e10 : tuple.eval N σ / 2 ^ (4 * fieldDegree (s.eval N σ) * j) ≤ tuple.eval N σ :=
      Nat.div_le_self _ _
    have e11 : tuple.eval N σ / 2 ^ (4 * fieldDegree (s.eval N σ) * j) %
        2 ^ (4 * fieldDegree (s.eval N σ)) < 2 ^ (4 * fieldDegree (s.eval N σ)) :=
      Nat.mod_lt _ (by positivity)
    have hR := maxv_rE N (acc :: j :: σ) (sh s) K (by simpa using hs) (by simpa using k1)
    have hS := maxv_signSeedE N (acc :: j :: σ) (sh s) (.c 4)
      (.mod (.div (sh tuple) (.pow2 (.mul (.mul (.c 4) (rE (sh s))) (.v 1))))
        (.pow2 (.mul (.c 4) (rE (sh s))))) (sh i) K (by simpa using hs) (by show 4 ≤ K; omega)
      (by
        simp only [E.maxv, E.eval, maxv_sh, eval_sh, eval_rE, List.getD_cons_zero,
          List.getD_cons_succ, max_le_iff]
        repeat' apply And.intro
        all_goals first | assumption | omega)
      (by simpa using hi) (by simpa using hK) (by simp only [eval_sh, E.eval]; exact hq4)
    have hV : (E.v 0).eval N (acc :: j :: σ) + (eqE (bitE (sh subset) (.v 1)) (.c 1)
        (eqE (signSeedE (sh s) (.c 4)
          (.mod (.div (sh tuple) (.pow2 (.mul (.mul (.c 4) (rE (sh s))) (.v 1))))
            (.pow2 (.mul (.c 4) (rE (sh s))))) (sh i)) (.c 1) (.c 0) (.c 2))
        (.c 1)).eval N (acc :: j :: σ) ≤ K := by
      simp only [E.eval, eval_eqE, List.getD_cons_zero]
      exact le_trans (Nat.add_le_add_left
        (ite_le (K := 2) (ite_le (K := 2) (by omega) (by omega)) (by omega)) _) (by omega)
    simp only [E.maxv, E.eval, eqE, bitE, maxv_sh, eval_sh, List.getD_cons_zero,
      List.getD_cons_succ, max_le_iff] at hV hS ⊢
    repeat' apply And.intro
    all_goals omega
theorem maxv_twosBitE (u k L b : E) (K : ℕ) (hu : u.maxv N σ ≤ K) (hk : k.maxv N σ ≤ K)
    (hL : L.maxv N σ ≤ K) (hb : b.maxv N σ ≤ K) (hK : 2 * 2 ^ L.eval N σ ≤ K) :
    (twosBitE u k L b).maxv N σ ≤ K := by
  have h1 : 2 ^ (if b.eval N σ < L.eval N σ then b.eval N σ else L.eval N σ) ≤ 2 ^ L.eval N σ :=
    Nat.pow_le_pow_right (by norm_num) (by split_ifs <;> omega)
  have hu' : u.eval N σ ≤ K := le_trans (eval_le_maxv N u σ) hu
  have hk' : k.eval N σ ≤ K := le_trans (eval_le_maxv N k σ) hk
  have hL' : L.eval N σ < 2 ^ L.eval N σ := Nat.lt_two_pow_self
  simp only [twosBitE, bitE, E.maxv, E.eval, max_le_iff]
  repeat' apply And.intro
  all_goals first | assumption | omega
theorem fieldCard_lt_poly (m : ℕ) (hm : m ≤ N + 1) : fieldCard m < 2 * (N + 2) := by
  have hx : 1 < max 2 m := by omega
  have h := Nat.pow_pred_clog_lt_self (by norm_num : 1 < 2) hx
  have hp := Nat.clog_pos (by norm_num : 1 < 2) hx
  obtain ⟨c, hc⟩ : ∃ c, Nat.clog 2 (max 2 m) = c + 1 := ⟨Nat.clog 2 (max 2 m) - 1, by omega⟩
  rw [hc] at h
  simp only [Nat.pred_succ] at h
  rw [fieldCard_eq', fieldDegree, hc, pow_succ]
  omega
theorem fieldCard_le_sq (m : ℕ) (hm : m ≤ N + 1) : fieldCard m ≤ (N + 2) ^ 2 := by
  have := fieldCard_lt_poly N m hm
  nlinarith
theorem fieldCard_pow_le_poly (m e : ℕ) (hm : m ≤ N + 1) : fieldCard m ^ e ≤ (N + 2) ^ (2 * e) := by
  rw [pow_mul]; exact Nat.pow_le_pow_left (fieldCard_le_sq N m hm) e
theorem poly_mono {c c' : ℕ} (h : c ≤ c') : (N + 2) ^ c ≤ (N + 2) ^ c' :=
  Nat.pow_le_pow_right (by omega) h
theorem four_fieldCard_sq_le (m c : ℕ) (hm : m ≤ N + 1) (hc : 6 ≤ c) :
    4 * fieldCard m ^ 2 ≤ (N + 2) ^ c := by
  have h1 := fieldCard_lt_poly N m hm
  have h2 : 4 * fieldCard m ^ 2 ≤ 16 * (N + 2) ^ 2 := by nlinarith
  have h3 : 16 ≤ (N + 2) ^ 4 := by
    calc (16 : ℕ) = 2 ^ 4 := by norm_num
      _ ≤ (N + 2) ^ 4 := Nat.pow_le_pow_left (by omega) 4
  calc 4 * fieldCard m ^ 2 ≤ 16 * (N + 2) ^ 2 := h2
    _ ≤ (N + 2) ^ 4 * (N + 2) ^ 2 := Nat.mul_le_mul_right _ h3
    _ = (N + 2) ^ 6 := by ring
    _ ≤ (N + 2) ^ c := poly_mono N hc
theorem maxv_fieldMulE_poly (m a b : E) (c : ℕ) (hc : 6 ≤ c) (hm0 : m.eval N σ ≤ N + 1)
    (hm : m.maxv N σ ≤ (N + 2) ^ c) (ha : a.maxv N σ ≤ (N + 2) ^ c)
    (hb : b.maxv N σ ≤ (N + 2) ^ c) : (fieldMulE m a b).maxv N σ ≤ (N + 2) ^ c :=
  maxv_fieldMulE N σ m a b _ hm ha hb (four_fieldCard_sq_le N _ c hm0 hc)
theorem maxv_fieldAddE_poly (m a b : E) (c : ℕ) (hc : 6 ≤ c) (hm0 : m.eval N σ ≤ N + 1)
    (hm : m.maxv N σ ≤ (N + 2) ^ c) (ha : a.maxv N σ ≤ (N + 2) ^ c)
    (hb : b.maxv N σ ≤ (N + 2) ^ c) : (fieldAddE m a b).maxv N σ ≤ (N + 2) ^ c :=
  maxv_fieldAddE N σ m a b _ hm ha hb (four_fieldCard_sq_le N _ c hm0 hc)
theorem maxv_fieldPowE_poly (m a d : E) (c : ℕ) (hc : 6 ≤ c) (hm0 : m.eval N σ ≤ N + 1)
    (hm : m.maxv N σ ≤ (N + 2) ^ c) (ha : a.maxv N σ ≤ (N + 2) ^ c)
    (hd : d.maxv N σ ≤ (N + 2) ^ c) : (fieldPowE m a d).maxv N σ ≤ (N + 2) ^ c :=
  maxv_fieldPowE N σ m a d _ hm ha hd (four_fieldCard_sq_le N _ c hm0 hc)
theorem maxv_fieldInvE_poly (m a : E) (c : ℕ) (hc : 6 ≤ c) (hm0 : m.eval N σ ≤ N + 1)
    (hm : m.maxv N σ ≤ (N + 2) ^ c) (ha : a.maxv N σ ≤ (N + 2) ^ c) :
    (fieldInvE m a).maxv N σ ≤ (N + 2) ^ c :=
  maxv_fieldInvE N σ m a _ hm ha (four_fieldCard_sq_le N _ c hm0 hc)
theorem maxv_fieldPolynomialCodeE_poly (m : E) (c : ℕ) (hc : 6 ≤ c) (hm0 : m.eval N σ ≤ N + 1)
    (hm : m.maxv N σ ≤ (N + 2) ^ c) : (fieldPolynomialCodeE m).maxv N σ ≤ (N + 2) ^ c :=
  maxv_fieldPolynomialCodeE N σ m _ hm (four_fieldCard_sq_le N _ c hm0 hc)
theorem maxv_traceBitE_poly (m a : E) (c : ℕ) (hc : 6 ≤ c) (hm0 : m.eval N σ ≤ N + 1)
    (hm : m.maxv N σ ≤ (N + 2) ^ c) (ha : a.maxv N σ ≤ (N + 2) ^ c) :
    (traceBitE m a).maxv N σ ≤ (N + 2) ^ c :=
  maxv_traceBitE N σ m a _ hm ha (four_fieldCard_sq_le N _ c hm0 hc)
theorem maxv_seedEvaluationE_poly (m t a i : E) (c : ℕ) (hc : 8 ≤ c) (hm0 : m.eval N σ ≤ N + 1)
    (ht0 : t.eval N σ ≤ 4) (hm : m.maxv N σ ≤ (N + 2) ^ c) (ht : t.maxv N σ ≤ (N + 2) ^ c)
    (ha : a.maxv N σ ≤ (N + 2) ^ c) (hi : i.maxv N σ ≤ (N + 2) ^ c) :
    (seedEvaluationE m t a i).maxv N σ ≤ (N + 2) ^ c :=
  maxv_seedEvaluationE N σ m t a i _ hm ht ha hi (four_fieldCard_sq_le N _ c hm0 (by omega))
    (le_trans (fieldCard_pow_le_poly N _ _ hm0) (poly_mono N (by omega)))
theorem maxv_signSeedE_poly (m t a i : E) (c : ℕ) (hc : 8 ≤ c) (hm0 : m.eval N σ ≤ N + 1)
    (ht0 : t.eval N σ ≤ 4) (hm : m.maxv N σ ≤ (N + 2) ^ c) (ht : t.maxv N σ ≤ (N + 2) ^ c)
    (ha : a.maxv N σ ≤ (N + 2) ^ c) (hi : i.maxv N σ ≤ (N + 2) ^ c) :
    (signSeedE m t a i).maxv N σ ≤ (N + 2) ^ c :=
  maxv_signSeedE N σ m t a i _ hm ht ha hi (four_fieldCard_sq_le N _ c hm0 (by omega))
    (le_trans (fieldCard_pow_le_poly N _ _ hm0) (poly_mono N (by omega)))
theorem maxv_subsetSignSumOffE_poly (k : ℕ) (s tuple subset i : E) (c : ℕ) (hc : 8 * k + 8 ≤ c)
    (hs0 : s.eval N σ ≤ N + 1) (hs : s.maxv N σ ≤ (N + 2) ^ c)
    (htu : tuple.maxv N σ ≤ (N + 2) ^ c) (hsub : subset.maxv N σ ≤ (N + 2) ^ c)
    (hi : i.maxv N σ ≤ (N + 2) ^ c) :
    (subsetSignSumOffE k s tuple subset i).maxv N σ ≤ (N + 2) ^ c := by
  have h2 : 2 ^ (k + 3) ≤ (N + 2) ^ c :=
    le_trans (Nat.pow_le_pow_left (by omega) _) (poly_mono N (by omega))
  have h3 : 2 * k + 4 ≤ 2 ^ (k + 3) := by
    have := Nat.lt_two_pow_self (n := k)
    rw [pow_add]; omega
  have h4 : 2 ^ k ≤ 2 ^ (k + 3) := Nat.pow_le_pow_right (by norm_num) (by omega)
  exact maxv_subsetSignSumOffE N σ k s tuple subset i _ hs htu hsub hi
    (four_fieldCard_sq_le N _ c hs0 (by omega))
    (le_trans (fieldCard_pow_le_poly N _ _ hs0) (poly_mono N (by omega)))
    (le_trans (fieldCard_pow_le_poly N _ _ hs0) (poly_mono N (by omega))) (by omega) (by omega)
end
end CE
end UC
end CommutativeRankNC.Approximation
end


