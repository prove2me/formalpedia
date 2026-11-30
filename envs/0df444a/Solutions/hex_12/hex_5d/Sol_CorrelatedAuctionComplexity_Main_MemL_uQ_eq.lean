-- Prove2me | solution 1 for CorrelatedAuctionComplexity.Main.MemL.uQ_eq
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T17:13:22.989392+00:00
-- url     : https://prove2.me/submissions/3665d1b5-a842-4e62-a566-1cb7873c312d

import Definitions.hex_25.hex_a8.Def_CorrelatedAuctionComplexity_Main_MemL
import Theorems.hex_a6.hex_db.Thm_CorrelatedAuctionComplexity_Main_MemL_decode_bridge
set_option autoImplicit false
namespace CorrelatedAuctionComplexity.Main.MemL.UQ
theorem size_mul_le' (a b : ℕ) : (a * b).size ≤ a.size + b.size := by
  rw [Nat.size_le, pow_add]
  have h1 := Nat.lt_size_self a
  have h2 := Nat.lt_size_self b
  exact Nat.mul_lt_mul'' h1 h2
theorem size_pow_le' (P e : ℕ) : (P ^ e).size ≤ e * P.size + 1 := by
  rw [Nat.size_le]
  rcases Nat.eq_zero_or_pos e with rfl | he
  · simp
  · calc P ^ e < (2 ^ P.size) ^ e := Nat.pow_lt_pow_left (Nat.lt_size_self P) (by omega)
      _ = 2 ^ (e * P.size) := by rw [← pow_mul, mul_comm]
      _ ≤ 2 ^ (e * P.size + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
theorem den_dvd_of_mul (x : ℚ) (Q : ℕ) (hQ : 0 < Q) (z : ℤ) (h : x * Q = z) : x.den ∣ Q := by
  have hQ' : (Q : ℚ) ≠ 0 := by exact_mod_cast hQ.ne'
  have hx : x = Rat.divInt z Q := by
    rw [Rat.divInt_eq_div, ← h]; push_cast; field_simp
  have := Rat.den_dvd z Q
  rw [← hx] at this
  exact_mod_cast this
theorem num_le_den_of (x : ℚ) (h0 : 0 ≤ x) (h1 : x ≤ 1) : x.num.natAbs ≤ x.den := by
  have hn : 0 ≤ x.num := Rat.num_nonneg.mpr h0
  have hd : (0:ℚ) < x.den := by exact_mod_cast x.den_pos
  have h2 : (x.num : ℚ) ≤ x.den := by
    have := Rat.num_div_den x
    rw [← this, div_le_one hd] at h1; exact h1
  have h3 : x.num ≤ (x.den : ℤ) := by exact_mod_cast h2
  have h4 := Int.natAbs_of_nonneg hn
  omega
def Good (P e : ℕ) (x : ℚ) : Prop := 0 ≤ x ∧ x ≤ 1 ∧ ∃ z : ℤ, x * (P : ℚ) ^ e = z
def QGood (P : ℕ) (q : ℚ × ℚ) : Prop :=
  0 ≤ q.1 ∧ 0 ≤ q.2 ∧ q.1 + q.2 ≤ 1 ∧ (∃ z : ℤ, q.1 * P = z) ∧ (∃ z : ℤ, q.2 * P = z)
theorem good0 (P e : ℕ) : Good P e 0 := ⟨le_refl _, by norm_num, 0, by simp⟩
theorem capQ_eq (S : ℕ) (x : ℚ) (P e : ℕ) (hP : 0 < P) (hx : Good P e x)
    (hS : e * P.size + 1 ≤ S) : capQ S x = x := by
  obtain ⟨h0, h1, z, hz⟩ := hx
  have hz' : x * ((P ^ e : ℕ) : ℚ) = z := by push_cast; exact hz
  have hd : x.den ∣ P ^ e := den_dvd_of_mul x (P ^ e) (pow_pos hP e) z hz'
  have hdle : x.den ≤ P ^ e := Nat.le_of_dvd (pow_pos hP e) hd
  have h2 : x.den.size ≤ S := le_trans (Nat.size_le_size hdle) (le_trans (size_pow_le' P e) hS)
  have h3 : x.num.natAbs.size ≤ S := le_trans (Nat.size_le_size (num_le_den_of x h0 h1)) h2
  simp [capQ, h2, h3]
def tieStepU (m : ℕ) (row : List ℚ) (q : ℚ × ℚ) : List ℚ :=
  (List.range (m + 1)).map fun k =>
    q.1 * row.getD k 0 + q.2 * (if k = 0 then 0 else row.getD (k - 1) 0)
def tieRowU (m : ℕ) (lts : List (ℚ × ℚ)) : List ℚ :=
  lts.foldl (tieStepU m) ((List.range (m + 1)).map fun k => if k = 0 then 1 else 0)
def winU (m : ℕ) (lts : List (ℚ × ℚ)) : ℚ :=
  ((List.range (m + 1)).map fun k => (tieRowU m lts).getD k 0 / ((k + 1 : ℕ) : ℚ)).sum
theorem getD_map_range (m : ℕ) (f : ℕ → ℚ) (k : ℕ) :
    ((List.range m).map f).getD k 0 = if k < m then f k else 0 := by
  by_cases hk : k < m
  · rw [List.getD_eq_getElem _ _ (by simpa using hk)]; simp [hk]
  · rw [List.getD_eq_default _ _ (by simpa using hk)]; simp [hk]
theorem good_step (P e _m : ℕ) (row : List ℚ) (q : ℚ × ℚ) (hq : QGood P q)
    (hrow : ∀ k, Good P e (row.getD k 0)) (k : ℕ) :
    Good P (e + 1) (q.1 * row.getD k 0 + q.2 * (if k = 0 then 0 else row.getD (k - 1) 0)) := by
  obtain ⟨hl0, ht0, hlt, ⟨zl, hzl⟩, ⟨zt, hzt⟩⟩ := hq
  have hc : Good P e (if k = 0 then 0 else row.getD (k - 1) 0) := by
    split_ifs
    · exact good0 P e
    · exact hrow _
  obtain ⟨ha0, ha1, za, hza⟩ := hrow k
  obtain ⟨hc0, hc1, zc, hzc⟩ := hc
  refine ⟨by positivity, ?_, zl * za + zt * zc, ?_⟩
  · nlinarith
  · push_cast
    rw [← hzl, ← hza, ← hzt, ← hzc]; ring
theorem fold_eq (S m P : ℕ) (hP : 0 < P) : ∀ (lts : List (ℚ × ℚ)) (row : List ℚ) (e : ℕ),
    (∀ q ∈ lts, QGood P q) → (∀ k, Good P e (row.getD k 0)) →
    (e + lts.length) * P.size + 1 ≤ S →
    lts.foldl (tieStepC S m) row = lts.foldl (tieStepU m) row := by
  intro lts
  induction lts with
  | nil => intros; rfl
  | cons q rest ih =>
    intro row e hq hrow hS
    simp only [List.foldl_cons]
    have hstep : tieStepC S m row q = tieStepU m row q := by
      unfold tieStepC tieStepU
      refine List.map_congr_left fun k _ => ?_
      refine capQ_eq S _ P (e + 1) hP (good_step P e m row q (hq q (by simp)) hrow k) ?_
      simp only [List.length_cons] at hS
      have : (e + 1) * P.size ≤ (e + (rest.length + 1)) * P.size :=
        Nat.mul_le_mul_right _ (by omega)
      omega
    rw [hstep]
    refine ih _ (e + 1) (fun q' hq' => hq q' (by simp [hq'])) ?_ ?_
    · intro k
      unfold tieStepU
      rw [getD_map_range]
      by_cases hk : k < m + 1
      · rw [if_pos hk]; exact good_step P e m row q (hq q (by simp)) hrow k
      · rw [if_neg hk]; exact good0 P (e + 1)
    · simp only [List.length_cons] at hS
      have : (e + 1 + rest.length) = (e + (rest.length + 1)) := by omega
      rw [this]; exact hS
theorem winC_eq (S m P N0 : ℕ) (hP : 0 < P) (lts : List (ℚ × ℚ))
    (hq : ∀ q ∈ lts, QGood P q) (hlen : lts.length ≤ N0) (hS : N0 * P.size + 1 ≤ S) :
    winC S m lts = winU m lts := by
  have : tieRowC S m lts = tieRowU m lts := by
    unfold tieRowC tieRowU
    refine fold_eq S m P hP lts _ 0 hq ?_ ?_
    · intro k
      rw [getD_map_range]
      by_cases hk : k < m + 1
      · rw [if_pos hk]
        by_cases hk0 : k = 0
        · rw [if_pos hk0]; exact ⟨by norm_num, by norm_num, 1, by simp⟩
        · rw [if_neg hk0]; exact good0 P 0
      · rw [if_neg hk]; exact good0 P 0
    · have : lts.length * P.size ≤ N0 * P.size := Nat.mul_le_mul_right _ hlen
      rw [zero_add]; omega
  unfold winC winU; rw [this]
def denProd (σ : List ℚ) : ℕ := (σ.map fun q => q.den).prod
theorem denProd_pos (σ : List ℚ) : 0 < denProd σ := by
  unfold denProd
  induction σ with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.prod_cons]; exact Nat.mul_pos a.den_pos ih
theorem size_denProd (σ : List ℚ) : (denProd σ).size ≤ (σ.map fun q => q.den.size).sum + 1 := by
  unfold denProd
  induction σ with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.prod_cons, List.sum_cons]
    exact le_trans (size_mul_le' _ _) (by omega)
theorem int_of_mem (σ : List ℚ) (q : ℚ) (hq : q ∈ σ) : ∃ z : ℤ, q * (denProd σ : ℚ) = z := by
  have hd : q.den ∣ denProd σ := List.dvd_prod (List.mem_map.mpr ⟨q, hq, rfl⟩)
  obtain ⟨c, hc⟩ := hd
  refine ⟨q.num * c, ?_⟩
  rw [hc]; push_cast
  rw [← mul_assoc, Rat.mul_den_eq_num]
theorem int_getD (σ : List ℚ) (x : ℕ) : ∃ z : ℤ, σ.getD x 0 * (denProd σ : ℚ) = z := by
  by_cases hx : x < σ.length
  · rw [List.getD_eq_getElem _ _ hx]; exact int_of_mem σ _ (List.getElem_mem _)
  · rw [List.getD_eq_default _ _ (by omega)]; exact ⟨0, by simp⟩
theorem int_sum (P : ℕ) (f : ℕ → ℚ) (hf : ∀ a, ∃ z : ℤ, f a * (P : ℚ) = z) :
    ∀ l : List ℕ, ∃ z : ℤ, (l.map f).sum * (P : ℚ) = z := by
  intro l
  induction l with
  | nil => exact ⟨0, by simp⟩
  | cons a l ih =>
    obtain ⟨z1, h1⟩ := hf a
    obtain ⟨z2, h2⟩ := ih
    exact ⟨z1 + z2, by simp only [List.map_cons, List.sum_cons]; push_cast; rw [← h1, ← h2]; ring⟩
theorem int_ltPair (ns : List ℕ) (cl : List (ℕ × ℚ)) (σ : List ℚ) (j : ℕ) (w b : ℚ) :
    (∃ z : ℤ, (ltPair ns cl σ j w b).1 * (denProd σ : ℚ) = z) ∧
    (∃ z : ℤ, (ltPair ns cl σ j w b).2 * (denProd σ : ℚ) = z) := by
  unfold ltPair
  exact ⟨int_sum _ _ (fun a => int_getD σ _) _, int_sum _ _ (fun a => int_getD σ _) _⟩
theorem winC_capS (ns : List ℕ) (σ : List ℚ) (m : ℕ) (lts : List (ℚ × ℚ))
    (hq : ∀ q ∈ lts, QGood (denProd σ) q) (hlen : lts.length ≤ nOf ns) :
    winC (capS ns σ) m lts = winU m lts := by
  refine winC_eq _ m (denProd σ) (nOf ns) (denProd_pos σ) lts hq hlen ?_
  have h := size_denProd σ
  unfold capS
  have : nOf ns * (denProd σ).size ≤ nOf ns * ((σ.map fun q => q.den.size).sum + 1) :=
    Nat.mul_le_mul_left _ h
  have h2 : 2 * (nOf ns + 1) * ((σ.map fun q => q.den.size).sum + 1) =
      nOf ns * ((σ.map fun q => q.den.size).sum + 1) +
        (nOf ns * ((σ.map fun q => q.den.size).sum + 1) + 2 * ((σ.map fun q => q.den.size).sum + 1)) := by
    ring
  omega
end CorrelatedAuctionComplexity.Main.MemL.UQ
namespace CorrelatedAuctionComplexity.Main.MemL.UQ
open Polynomial
noncomputable def ltPoly (lts : List (ℚ × ℚ)) : ℚ[X] := (lts.map fun q => C q.1 + C q.2 * X).prod
theorem coeff_step (p : ℚ[X]) (a b : ℚ) (k : ℕ) :
    (p * (C a + C b * X)).coeff k = a * p.coeff k + b * (if k = 0 then 0 else p.coeff (k - 1)) := by
  have : p * (C a + C b * X) = C a * p + C b * (p * X) := by ring
  rw [this, coeff_add, coeff_C_mul, coeff_C_mul]
  rcases k with _ | k
  · simp
  · simp [coeff_mul_X]
theorem fold_poly (m : ℕ) : ∀ (lts : List (ℚ × ℚ)) (p : ℚ[X]),
    lts.foldl (tieStepU m) ((List.range (m + 1)).map p.coeff) =
      (List.range (m + 1)).map (p * ltPoly lts).coeff := by
  intro lts
  induction lts with
  | nil => intro p; simp [ltPoly]
  | cons q rest ih =>
    intro p
    simp only [List.foldl_cons]
    have : tieStepU m ((List.range (m + 1)).map p.coeff) q =
        (List.range (m + 1)).map (p * (C q.1 + C q.2 * X)).coeff := by
      unfold tieStepU
      refine List.map_congr_left fun k hk => ?_
      have hk' : k < m + 1 := List.mem_range.mp hk
      rw [coeff_step, getD_map_range, getD_map_range, if_pos hk']
      by_cases hk0 : k = 0
      · rw [if_pos hk0, if_pos hk0]
      · rw [if_neg hk0, if_neg hk0, if_pos (by omega)]
    rw [this, ih]
    rw [show ltPoly (q :: rest) = (C q.1 + C q.2 * X) * ltPoly rest by simp [ltPoly], mul_assoc]
theorem tieRowU_eq (m : ℕ) (lts : List (ℚ × ℚ)) :
    tieRowU m lts = (List.range (m + 1)).map (ltPoly lts).coeff := by
  unfold tieRowU
  have : ((List.range (m + 1)).map fun k => if k = 0 then (1 : ℚ) else 0) =
      (List.range (m + 1)).map (1 : ℚ[X]).coeff := by
    refine List.map_congr_left fun k _ => ?_
    rw [coeff_one]
  rw [this, fold_poly, one_mul]
theorem list_sum_range {R : Type} [AddCommMonoid R] (f : ℕ → R) (M : ℕ) :
    ((List.range M).map f).sum = ∑ k ∈ Finset.range M, f k := by
  induction M with
  | zero => simp
  | succ M ih => rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]; simp
noncomputable def Lfun (m : ℕ) (p : ℝ[X]) : ℝ := ∑ k ∈ Finset.range (m + 1), p.coeff k / ((k : ℝ) + 1)
theorem winU_eq (m : ℕ) (lts : List (ℚ × ℚ)) :
    ((winU m lts : ℚ) : ℝ) =
      Lfun m ((lts.map fun q => C (q.1 : ℝ) + C (q.2 : ℝ) * X).prod) := by
  have hmap : (ltPoly lts).map (Rat.castHom ℝ) = (lts.map fun q => C (q.1 : ℝ) + C (q.2 : ℝ) * X).prod := by
    simp [ltPoly, Polynomial.map_list_prod, List.map_map, Function.comp_def]
  rw [← hmap]
  unfold winU Lfun
  rw [tieRowU_eq, list_sum_range]
  push_cast
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [getD_map_range, if_pos (Finset.mem_range.mp hk), coeff_map]
  simp
theorem Lfun_sum {ι : Type} (m : ℕ) (s : Finset ι) (f : ι → ℝ[X]) :
    Lfun m (∑ x ∈ s, f x) = ∑ x ∈ s, Lfun m (f x) := by
  unfold Lfun
  simp only [finsetSum_coeff, Finset.sum_div]
  exact Finset.sum_comm
theorem Lfun_monomial (m K : ℕ) (w : ℝ) (hK : K ≤ m) : Lfun m (C w * X ^ K) = w / ((K : ℝ) + 1) := by
  unfold Lfun
  simp only [coeff_C_mul_X_pow, ite_div, zero_div]
  rw [Finset.sum_ite_eq' (Finset.range (m + 1)) K, if_pos (Finset.mem_range.mpr (by omega))]
theorem expect_formula {N : Type} [Fintype N] [DecidableEq N] (S : Finset ℚ)
    (p : N → {q // q ∈ S} → ℝ) (i : N) (b : {q // q ∈ S}) (v : N → ℚ) (m : ℕ)
    (hm : Fintype.card N ≤ m + 1) :
    expectation (deviation p i b) (fun a => ((singlePayoff Finset.univ v (fun j => (a j).val) i : ℚ) : ℝ)) =
      ((v i : ℝ) - (b.val : ℝ)) * Lfun m (∏ j ∈ Finset.univ.erase i,
        (C (∑ c, if c.val < b.val then p j c else 0) + C (∑ c, if c.val = b.val then p j c else 0) * X)) := by
  set F : N → {q // q ∈ S} → ℝ[X] := fun j c => if j = i then (if c = b then 1 else 0) else
     (C (if c.val < b.val then p j c else 0) + C (if c.val = b.val then p j c else 0) * X) with hFdef
  have hprod : ∏ j ∈ Finset.univ.erase i,
      (C (∑ c, if c.val < b.val then p j c else 0) + C (∑ c, if c.val = b.val then p j c else 0) * X) =
      ∏ j, ∑ c, F j c := by
    rw [← Finset.mul_prod_erase Finset.univ (fun j => ∑ c, F j c) (Finset.mem_univ i)]
    have hi : ∑ c, F i c = 1 := by simp [F]
    rw [hi, one_mul]
    refine Finset.prod_congr rfl fun j hj => ?_
    have hji : j ≠ i := Finset.ne_of_mem_erase hj
    simp only [F, if_neg hji, Finset.sum_add_distrib, ← Finset.sum_mul, map_sum]
  rw [hprod, Fintype.prod_sum, Lfun_sum, Finset.mul_sum]
  unfold expectation AGT.profileProb
  refine Finset.sum_congr rfl fun a _ => ?_
  have hdev : ∏ j, deviation p i b j (a j) =
      (if a i = b then 1 else 0) * ∏ j ∈ Finset.univ.erase i, p j (a j) := by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
    congr 1
    · simp [deviation]
    · refine Finset.prod_congr rfl fun j hj => ?_
      simp [deviation, Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  have hF : ∏ j, F j (a j) = (if a i = b then 1 else 0) * ∏ j ∈ Finset.univ.erase i, F j (a j) := by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
    congr 1
    simp [F]
  rw [hdev, hF]
  by_cases hab : a i = b
  · rw [if_pos hab, if_pos hab, one_mul, one_mul]
    by_cases hall : ∀ j, (a j).val ≤ b.val
    · have hFj : ∀ j ∈ Finset.univ.erase i, F j (a j) =
          C (p j (a j)) * X ^ (if (a j).val = b.val then 1 else 0) := by
        intro j hj
        have hji := Finset.ne_of_mem_erase hj
        simp only [F, if_neg hji]
        by_cases he : (a j).val = b.val
        · have hlt : ¬ (a j).val < b.val := by rw [he]; exact lt_irrefl _
          simp [he]
        · have hlt : (a j).val < b.val := lt_of_le_of_ne (hall j) he
          simp [he, hlt]
      set K : ℕ := ∑ j ∈ Finset.univ.erase i, (if (a j).val = b.val then 1 else 0) with hK
      have hKle : K ≤ m := by
        have h1 : K ≤ (Finset.univ.erase i).card := by
          calc K ≤ ∑ j ∈ Finset.univ.erase i, 1 :=
                Finset.sum_le_sum (fun j _ => by split_ifs <;> omega)
            _ = (Finset.univ.erase i).card := by simp
        rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ] at h1
        omega
      rw [Finset.prod_congr rfl hFj, Finset.prod_mul_distrib, ← map_prod, Finset.prod_pow_eq_pow_sum,
        ← hK, Lfun_monomial m K _ hKle]
      have hsum : (∑ j, if (a j).val = b.val then 1 else 0 : ℕ) = K + 1 := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), hab, hK]
        simp only [if_true]
        omega
      have hpay : singlePayoff Finset.univ v (fun j => (a j).val) i =
          (v i - b.val) / ((K : ℚ) + 1) := by
        unfold singlePayoff
        beta_reduce
        rw [if_pos ⟨Finset.mem_univ _, fun j _ => by rw [hab]; exact hall j⟩, Finset.card_filter]
        rw [Finset.sum_congr rfl (g := fun j => if (a j).val = b.val then 1 else 0) ?_, hsum, hab]
        · push_cast; ring
        · intro j _
          by_cases h : (a j).val = b.val
          · rw [if_pos h, if_pos]
            intro k _; rw [h]; exact hall k
          · rw [if_neg h, if_neg]
            intro h'
            apply h
            have := h' i (Finset.mem_univ i)
            rw [hab] at this
            exact le_antisymm (hall j) this
      beta_reduce
      rw [hpay]
      push_cast
      ring
    · push Not at hall
      obtain ⟨j, hj⟩ := hall
      have hji : j ≠ i := by rintro rfl; rw [hab] at hj; exact lt_irrefl _ hj
      have hz : F j (a j) = 0 := by
        have h1 : ¬ (a j).val < b.val := not_lt.mpr hj.le
        have h2 : (a j).val ≠ b.val := ne_of_gt hj
        simp only [F, if_neg hji, if_neg h1, if_neg h2, map_zero, zero_mul, add_zero]
      have hz' : ∏ j ∈ Finset.univ.erase i, F j (a j) = 0 :=
        Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ _⟩) hz
      rw [hz']
      have hpay : singlePayoff Finset.univ v (fun j => (a j).val) i = 0 := by
        unfold singlePayoff
        beta_reduce
        rw [if_neg]
        rintro ⟨_, h⟩
        have := h j (Finset.mem_univ _)
        rw [hab] at this
        exact absurd hj (not_lt.mpr this)
      beta_reduce
      rw [hpay]
      simp [Lfun]
  · rw [if_neg hab, if_neg hab]
    simp [Lfun]
end CorrelatedAuctionComplexity.Main.MemL.UQ
namespace CorrelatedAuctionComplexity.Main.MemL.UQ
open Polynomial
theorem filter_map_sum {R : Type} [AddCommMonoid R] (p : ℕ → Bool) (f : ℕ → R) (l : List ℕ) :
    ((l.filter p).map f).sum = (l.map fun d => if p d then f d else 0).sum := by
  induction l with
  | nil => simp
  | cons a l ih => by_cases h : p a <;> simp [h, ih]
theorem filter_map_prod {R : Type} [CommMonoid R] (p : ℕ → Bool) (f : ℕ → R) (l : List ℕ) :
    ((l.filter p).map f).prod = (l.map fun d => if p d then f d else 1).prod := by
  induction l with
  | nil => simp
  | cons a l ih => by_cases h : p a <;> simp [h, ih]
theorem list_prod_range {R : Type} [CommMonoid R] (f : ℕ → R) (M : ℕ) :
    ((List.range M).map f).prod = ∏ k ∈ Finset.range M, f k := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [List.range_succ, List.map_append, List.prod_append, ih, Finset.prod_range_succ]; simp
theorem ordered_nodup (S : Finset ℚ) : (ordered S).Nodup := by
  unfold ordered; exact Finset.sort_nodup _ _
theorem ordered_mem (S : Finset ℚ) (c : {q // q ∈ S}) : c ∈ ordered S := by
  simp [ordered]
theorem ordered_length (S : Finset ℚ) : (ordered S).length = S.card := by
  simp [ordered]
theorem bidsum_eq (ns : List ℕ) {n : ℕ} (A : DFPA (Fin n)) (hk : kOf ns = A.bids.card)
    (hbid : (List.range (kOf ns)).map (bidAt ns) = (ordered A.bids).map Subtype.val)
    (p : ℕ → Bool) (r : ℚ → Bool) (hpr : ∀ a, p a = r (bidAt ns a)) (g : ℕ → ℚ) :
    (((List.range (kOf ns)).filter p).map g).sum =
      ∑ c : A.Bid, if r c.val then g ((ordered A.bids).idxOf c) else 0 := by
  have hnd := ordered_nodup A.bids
  have hmem := ordered_mem A.bids
  have hLlen := ordered_length A.bids
  have hbidA : ∀ a (ha : a < (ordered A.bids).length), bidAt ns a = ((ordered A.bids)[a]).val := by
    intro a ha
    have h : ((List.range (kOf ns)).map (bidAt ns)).getD a 0 =
        ((ordered A.bids).map Subtype.val).getD a 0 := by rw [hbid]
    rw [getD_map_range, if_pos (by omega), List.getD_eq_getElem _ _ (by simpa using ha),
      List.getElem_map] at h
    exact h
  rw [filter_map_sum, list_sum_range]
  let e := List.Nodup.getEquivOfForallMemList (ordered A.bids) hnd hmem
  calc ∑ a ∈ Finset.range (kOf ns), (if p a then g a else 0)
      = ∑ a ∈ Finset.range (ordered A.bids).length, (if r (bidAt ns a) then g a else 0) := by
        rw [hLlen, hk]
        exact Finset.sum_congr rfl fun a _ => by rw [hpr]
    _ = ∑ a : Fin (ordered A.bids).length, (if r (bidAt ns a) then g a else 0) :=
        (Fin.sum_univ_eq_sum_range (fun a => if r (bidAt ns a) then g a else 0) _).symm
    _ = ∑ a : Fin (ordered A.bids).length,
          (fun c : A.Bid => if r c.val then g ((ordered A.bids).idxOf c) else 0) (e a) := by
        refine Finset.sum_congr rfl fun a _ => ?_
        show (if r (bidAt ns a) then g a else 0) =
          (if r ((ordered A.bids).get a).val then g ((ordered A.bids).idxOf ((ordered A.bids).get a)) else 0)
        rw [List.get_eq_getElem, hnd.idxOf_getElem, ← hbidA a a.isLt]
    _ = _ := Fintype.sum_equiv e _ _ (fun _ => rfl)
theorem ltPair_eq (s : List Bool) (n : ℕ) (A : DFPA (Fin n)) (hdec : decodeD s = some ⟨n, A⟩)
    (hwf : A.WellFormed 1) (σ : List ℚ) (j : Fin n) (w : A.TypeAt j) (b : A.Bid) :
    ltPair (nsOf s) (clonesA A) σ j.val w.val b.val =
      (∑ c : A.Bid, if c.val < b.val then pOfL A σ j w c else 0,
       ∑ c : A.Bid, if c.val = b.val then pOfL A σ j w c else 0) := by
  obtain ⟨_, hk, _, hbid, _, _⟩ := decode_bridge s n A hdec hwf
  unfold ltPair
  rw [bidsum_eq (nsOf s) A hk hbid (fun a => decide (bidAt (nsOf s) a < b.val))
      (fun x => decide (x < b.val)) (fun a => rfl),
    bidsum_eq (nsOf s) A hk hbid (fun a => decide (bidAt (nsOf s) a = b.val))
      (fun x => decide (x = b.val)) (fun a => rfl)]
  simp only [decide_eq_true_eq, pOfL, hk]
noncomputable def lQ {n : ℕ} (A : DFPA (Fin n)) (σ : List ℚ) (d : Fin A.prior.length) (b : A.Bid)
    (j : Fin n) : ℚ :=
  ∑ c : A.Bid, if c.val < b.val then pOfL A σ j (A.atomType d j) c else 0
noncomputable def tQ {n : ℕ} (A : DFPA (Fin n)) (σ : List ℚ) (d : Fin A.prior.length) (b : A.Bid)
    (j : Fin n) : ℚ :=
  ∑ c : A.Bid, if c.val = b.val then pOfL A σ j (A.atomType d j) c else 0
noncomputable def phiQ {n : ℕ} (A : DFPA (Fin n)) (σ : List ℚ) (d : Fin A.prior.length) (b : A.Bid)
    (j : ℕ) : ℚ × ℚ :=
  if h : j < n then (lQ A σ d b ⟨j, h⟩, tQ A σ d b ⟨j, h⟩) else (0, 0)
theorem qgood_phi (s : List Bool) (n : ℕ) (A : DFPA (Fin n)) (hdec : decodeD s = some ⟨n, A⟩)
    (hwf : A.WellFormed 1) (σ : List ℚ) (hleg : A.Legal (A.realProfile (pOfL A σ)))
    (d : Fin A.prior.length) (b : A.Bid) (j : ℕ) : QGood (denProd σ) (phiQ A σ d b j) := by
  unfold phiQ
  split_ifs with hj
  · set jj : Fin n := ⟨j, hj⟩
    have hint := int_ltPair (nsOf s) (clonesA A) σ jj.val (A.atomType d jj).val b.val
    rw [ltPair_eq s n A hdec hwf σ jj (A.atomType d jj) b] at hint
    obtain ⟨hnn, hs⟩ := (hleg jj (A.atomType d jj)).1
    have hnnQ : ∀ c, 0 ≤ pOfL A σ jj (A.atomType d jj) c := fun c => by
      have := hnn c
      unfold DFPA.realProfile at this
      exact_mod_cast this
    have hsQ : ∑ c, pOfL A σ jj (A.atomType d jj) c = 1 := by
      have := hs
      unfold DFPA.realProfile at this
      exact_mod_cast this
    refine ⟨Finset.sum_nonneg fun c _ => by split_ifs; exact hnnQ c; exact le_refl _,
      Finset.sum_nonneg fun c _ => by split_ifs; exact hnnQ c; exact le_refl _, ?_, hint.1, hint.2⟩
    show lQ A σ d b jj + tQ A σ d b jj ≤ 1
    unfold lQ tQ
    rw [← Finset.sum_add_distrib, ← hsQ]
    refine Finset.sum_le_sum fun c _ => ?_
    have := hnnQ c
    by_cases h1 : c.val < b.val
    · have h2 : c.val ≠ b.val := ne_of_lt h1
      rw [if_pos h1, if_neg h2]; linarith
    · rw [if_neg h1]; split_ifs <;> linarith
  · exact ⟨le_refl _, le_refl _, by norm_num, ⟨0, by simp⟩, ⟨0, by simp⟩⟩
theorem atomWin_eq (s : List Bool) (n : ℕ) (A : DFPA (Fin n)) (hdec : decodeD s = some ⟨n, A⟩)
    (hwf : A.WellFormed 1) (σ : List ℚ) (hleg : A.Legal (A.realProfile (pOfL A σ)))
    (i : Fin n) (d : Fin A.prior.length) (b : A.Bid) :
    ((atomWin (nsOf s) (clonesA A) σ d.val i.val b.val : ℚ) : ℝ) =
      Lfun n (∏ j ∈ Finset.univ.erase i,
        (C (∑ c : A.Bid, if c.val < b.val then A.realProfile (pOfL A σ) j (A.atomType d j) c else 0) +
         C (∑ c : A.Bid, if c.val = b.val then A.realProfile (pOfL A σ) j (A.atomType d j) c else 0) * X)) := by
  obtain ⟨hn, _, _, _, hvm, _⟩ := decode_bridge s n A hdec hwf
  have hlts : (((List.range (nOf (nsOf s))).filter fun j => decide (j ≠ i.val)).map fun j =>
        ltPair (nsOf s) (clonesA A) σ j (valAt (nsOf s) d.val j) b.val) =
      ((List.range n).filter fun j => decide (j ≠ i.val)).map (phiQ A σ d b) := by
    rw [hn]
    refine List.map_congr_left fun j hj => ?_
    have hjn : j < n := List.mem_range.mp (List.mem_filter.mp hj).1
    have hv : valAt (nsOf s) d.val j = (A.atomType d ⟨j, hjn⟩).val := (hvm d ⟨j, hjn⟩).1
    rw [hv]
    have h2 := ltPair_eq s n A hdec hwf σ ⟨j, hjn⟩ (A.atomType d ⟨j, hjn⟩) b
    refine h2.trans ?_
    simp only [phiQ, dif_pos hjn, lQ, tQ]
  unfold atomWin
  rw [hlts, winC_capS (nsOf s) σ (nOf (nsOf s)) _ (fun q hq => by
      obtain ⟨j, _, rfl⟩ := List.mem_map.mp hq
      exact qgood_phi s n A hdec hwf σ hleg d b j) (by
      rw [hn, List.length_map]
      exact le_trans (List.length_filter_le _ _) (by rw [List.length_range])), winU_eq, hn]
  congr 1
  rw [List.map_map, filter_map_prod, list_prod_range, ← Fin.prod_univ_eq_prod_range,
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  simp only [ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, if_false, one_mul]
  refine Finset.prod_congr rfl fun j hj => ?_
  have hji : j.val ≠ i.val := Fin.val_ne_of_ne (Finset.ne_of_mem_erase hj)
  simp only [hji, not_false_eq_true, decide_true, if_true, Function.comp_apply, phiQ, dif_pos j.isLt,
    lQ, tQ, DFPA.realProfile]
  simp only [Fin.eta, Rat.cast_sum, apply_ite (Rat.cast : ℚ → ℝ), Rat.cast_zero]
theorem uQ_eq_core (s : List Bool) (n : ℕ) (A : DFPA (Fin n))
    (hdec : decodeD s = some ⟨n, A⟩) (hwf : A.WellFormed 1) (σ : List ℚ)
    (hleg : A.Legal (A.realProfile (pOfL A σ))) (i : Fin n)
    (v : A.TypeAt i) (b : A.Bid) :
    ((uQ (nsOf s) (clonesL (nsOf s)) σ i.val v.val b.val : ℚ) : ℝ) =
      A.pureUtility (A.realProfile (pOfL A σ)) i v b := by
  obtain ⟨_, _, hm, _, hvm, hcl⟩ := decode_bridge s n A hdec hwf
  rw [hcl]
  unfold uQ DFPA.pureUtility DFPA.marginal
  rw [Rat.cast_div]
  congr 1
  · rw [filter_map_sum, list_sum_range, hm, ← Fin.sum_univ_eq_sum_range, Rat.cast_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    beta_reduce
    rw [(hvm d i).1]
    by_cases hdv : A.prior[d].value i = v.val
    · rw [if_pos (by simpa using hdv), if_pos hdv, Rat.cast_mul, Rat.cast_mul, Rat.cast_sub, (hvm d i).2,
        atomWin_eq s n A hdec hwf σ hleg i d b, expect_formula A.bids _ i b _ n (by simp)]
      beta_reduce
      rw [hdv]
    · rw [if_neg (by simpa using hdv), if_neg hdv]; simp
  · rw [filter_map_sum, list_sum_range, hm, ← Fin.sum_univ_eq_sum_range, Rat.cast_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    beta_reduce
    rw [(hvm d i).1]
    by_cases hdv : A.prior[d].value i = v.val
    · rw [if_pos (by simpa using hdv), if_pos hdv, (hvm d i).2]
    · rw [if_neg (by simpa using hdv), if_neg hdv]; simp
end CorrelatedAuctionComplexity.Main.MemL.UQ
open CorrelatedAuctionComplexity.Main CorrelatedAuctionComplexity.Main.MemL in
theorem solution (s : List Bool) (n : ℕ) (A : DFPA (Fin n))
    (hdec : decodeD s = some ⟨n, A⟩) (hwf : A.WellFormed 1) (σ : List ℚ)
    (hlen : σ.length = dimL (nsOf s)) (hleg : A.Legal (A.realProfile (pOfL A σ))) (i : Fin n)
    (v : A.TypeAt i) (b : A.Bid) :
    ((uQ (nsOf s) (clonesL (nsOf s)) σ i.val v.val b.val : ℚ) : ℝ) =
      A.pureUtility (A.realProfile (pOfL A σ)) i v b :=
  CorrelatedAuctionComplexity.Main.MemL.UQ.uQ_eq_core s n A hdec hwf σ hleg i v b
