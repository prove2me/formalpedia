-- Prove2me | solution 1 for HypercliqueCircuits.Circuits.lemma_6
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-06T12:12:52.894566+00:00
-- url     : https://prove2.me/submissions/8cd0e423-0d64-49fb-b667-1899bcff6287

import Definitions.hex_4e.hex_56.Def_HypercliqueCircuits_Circuits_Transpose
import Definitions.hex_9b.hex_c1.Def_HypercliqueCircuits_Circuits_Machine

open HypercliqueCircuits.Circuits

theorem hc6_inl {q : ℕ} (u x y : Fin q) (h : factor (.inl u) x y ≠ 0) : x = u ∧ y = u := by
  simp only [factor] at h
  by_contra hc; exact h (if_neg hc)

theorem hc6_inr {q : ℕ} (s : Bool) (p : OffPair q) (x y : Fin q)
    (h : factor (.inr (s, p)) x y ≠ 0) :
    (x = p.val.1 ∧ y = p.val.2) ∨ (x = p.val.2 ∧ y = p.val.1) := by
  simp only [factor] at h
  by_contra hc
  push Not at hc
  apply h
  rw [if_neg (fun e => hc.1 e.1 e.2), if_neg (fun e => hc.2 e.1 e.2)]; rfl

theorem hc6_factor_inj {q : ℕ} (b b' : BasisLabel q) (x y : Fin q)
    (h : factor b x y ≠ 0) (h' : factor b' x y ≠ 0) (hs : skew b = skew b') : b = b' := by
  rcases b with u | ⟨s, ⟨⟨a, c⟩, hac⟩⟩ <;> rcases b' with u' | ⟨s', ⟨⟨a', c'⟩, hac'⟩⟩
  · obtain ⟨h1, -⟩ := hc6_inl _ _ _ h
    obtain ⟨h2, -⟩ := hc6_inl _ _ _ h'
    rw [← h1, ← h2]
  · obtain ⟨h1, h2⟩ := hc6_inl _ _ _ h
    have := hc6_inr _ _ _ _ h'
    simp only at hac' this
    rw [Fin.lt_def] at hac'
    rcases this with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> subst e1 e2 <;> simp_all
  · obtain ⟨h1, h2⟩ := hc6_inl _ _ _ h'
    have := hc6_inr _ _ _ _ h
    simp only at hac this
    rw [Fin.lt_def] at hac
    rcases this with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> subst e1 e2 <;> simp_all
  · simp only [skew] at hs
    subst hs
    have t1 := hc6_inr _ _ _ _ h
    have t2 := hc6_inr _ _ _ _ h'
    simp only at hac hac' t1 t2
    rw [Fin.lt_def] at hac hac'
    have : a = a' ∧ c = c' := by
      simp only [Fin.ext_iff] at t1 t2 ⊢
      omega
    obtain ⟨rfl, rfl⟩ := this
    rfl

theorem hc6_card_le (B d : ℕ) :
    (supportEdges B d).card ≤
      ((Finset.univ : Finset (Finset (Fin d))).filter (fun T => T.card ≤ d / B)).card *
        ((2^B)^d * (2^B)^d) := by
  classical
  let J : Label (2^B) d × Digits (2^B) d → Digits (2^B) d := fun e =>
    if h : ∃ j : Digits (2^B) d, basisMatrix e.1 e.2 j ≠ 0 then h.choose else e.2
  have hJ : ∀ e ∈ supportEdges B d, basisMatrix e.1 e.2 (J e) ≠ 0 := by
    intro e he
    unfold supportEdges at he
    rw [Finset.mem_filter] at he
    have hx := he.2.2
    simp only [J, dif_pos hx]
    exact hx.choose_spec
  let g : Label (2^B) d × Digits (2^B) d → Finset (Fin d) × (Digits (2^B) d × Digits (2^B) d) :=
    fun e => (Finset.univ.filter (fun p => skew (e.1 p) = false), e.2, J e)
  have key := Finset.card_le_card_of_injOn (s := supportEdges B d) g
    (t := ((Finset.univ : Finset (Finset (Fin d))).filter (fun T => T.card ≤ d / B)) ×ˢ
      (Finset.univ ×ˢ Finset.univ)) ?_ ?_
  · simpa [Finset.card_product, Finset.card_univ, Fintype.card_fun, Fintype.card_fin] using key
  · intro e he
    have he' := he
    unfold supportEdges at he'
    rw [Finset.mem_coe, Finset.mem_filter] at he'
    have hsplit := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin d))) (fun p => skew (e.1 p) = false)
    have hneg : (Finset.univ.filter (fun p => ¬ skew (e.1 p) = false)) =
        Finset.univ.filter (fun p => skew (e.1 p) = true) := by
      ext p; simp
    rw [hneg] at hsplit
    have ha : aCount e.1 = (Finset.univ.filter (fun p => skew (e.1 p) = true)).card := rfl
    simp only [Finset.card_univ, Fintype.card_fin] at hsplit
    simp only [g, Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_filter,
      Finset.mem_univ, true_and, and_true]
    omega
  · intro e he e' he' hg
    simp only [g, Prod.mk.injEq] at hg
    obtain ⟨hT, h2, hj⟩ := hg
    have n1 := hJ e he
    have n2 := hJ e' he'
    unfold basisMatrix at n1 n2
    rw [Finset.prod_ne_zero_iff] at n1 n2
    refine Prod.ext ?_ h2
    funext p
    apply hc6_factor_inj _ _ (e.2 p) (J e p) (n1 p (Finset.mem_univ _))
    · rw [h2, hj]; exact n2 p (Finset.mem_univ _)
    · have := congrArg (fun T => p ∈ T) hT
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, eq_iff_iff] at this
      cases h1 : skew (e.1 p) <;> cases h2' : skew (e'.1 p) <;> simp_all

theorem hc6_tail (ε : ℝ) (B : ℕ) (hB : Admissible ε B) (d : ℕ) :
    (((Finset.univ : Finset (Finset (Fin d))).filter (fun T => T.card ≤ d / B)).card : ℝ) ≤
      (2 : ℝ) ^ (ε * d / 2) := by
  obtain ⟨hε, -, hB16, hadm⟩ := hB
  have hBpos : (0 : ℝ) < B := by exact_mod_cast (by omega : 0 < B)
  have hB1 : (1 : ℝ) ≤ B := by exact_mod_cast (by omega : 1 ≤ B)
  set k := d / B
  have step1 : (((Finset.univ : Finset (Finset (Fin d))).filter (fun T => T.card ≤ k)).card : ℝ)
      ≤ (B : ℝ) ^ k * (1 / B + 1) ^ d := by
    rw [Finset.card_eq_sum_ones, Nat.cast_sum]
    calc ∑ T ∈ (Finset.univ : Finset (Finset (Fin d))).filter (fun T => T.card ≤ k), ((1 : ℕ) : ℝ)
        ≤ ∑ T ∈ (Finset.univ : Finset (Finset (Fin d))).filter (fun T => T.card ≤ k),
            (B : ℝ) ^ k * (1 / B) ^ T.card := by
          apply Finset.sum_le_sum
          intro T hT
          rw [Finset.mem_filter] at hT
          have : (B : ℝ) ^ k * (1 / B) ^ T.card = (B : ℝ) ^ (k - T.card) := by
            rw [one_div, inv_pow, ← div_eq_mul_inv, pow_sub₀ _ hBpos.ne' hT.2, div_eq_mul_inv]
          rw [this]; simpa using one_le_pow₀ hB1
      _ ≤ ∑ T ∈ (Finset.univ : Finset (Finset (Fin d))), (B : ℝ) ^ k * (1 / B) ^ T.card := by
          apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          intros; positivity
      _ = (B : ℝ) ^ k * (1 / B + 1) ^ d := by
          rw [← Finset.mul_sum, ← Finset.powerset_univ]
          have := Finset.sum_pow_mul_eq_add_pow (1 / (B : ℝ)) 1 (Finset.univ : Finset (Fin d))
          simp only [one_pow, mul_one, Finset.card_univ, Fintype.card_fin] at this
          rw [this]
  refine step1.trans ?_
  have hk : (k : ℝ) ≤ d / B := by
    rw [le_div_iff₀ hBpos]; exact_mod_cast Nat.div_mul_le_self d B
  have s2 : (B : ℝ) ^ k ≤ (B : ℝ) ^ ((d : ℝ) / B) := by
    rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le hB1 hk
  have s3 : (1 / (B : ℝ) + 1) ^ d ≤ Real.exp 1 ^ ((d : ℝ) / B) := by
    calc (1 / (B : ℝ) + 1) ^ d ≤ (Real.exp (1 / B)) ^ d :=
          pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (1 / (B : ℝ))]) d
      _ = Real.exp ((d : ℝ) / B) := by rw [← Real.exp_nat_mul]; congr 1; field_simp
      _ = Real.exp 1 ^ ((d : ℝ) / B) := by rw [Real.exp_one_rpow]
  have s4 : (B : ℝ) ^ ((d : ℝ) / B) * Real.exp 1 ^ ((d : ℝ) / B) =
      ((Real.exp 1 * B) ^ (2 : ℝ)) ^ ((d : ℝ) / (2 * B)) := by
    rw [← Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul (by positivity)]
    rw [mul_comm (B : ℝ)]
    congr 1; field_simp
  have s5 : ((Real.exp 1 * B) ^ (2 : ℝ)) ^ ((d : ℝ) / (2 * B)) ≤
      ((2 : ℝ) ^ (ε * B)) ^ ((d : ℝ) / (2 * B)) := by
    apply Real.rpow_le_rpow (by positivity) _ (by positivity)
    rw [Real.rpow_two]; exact hadm
  have s6 : ((2 : ℝ) ^ (ε * B)) ^ ((d : ℝ) / (2 * B)) = (2 : ℝ) ^ (ε * d / 2) := by
    rw [← Real.rpow_mul (by norm_num)]; congr 1; field_simp
  calc (B : ℝ) ^ k * (1 / B + 1) ^ d
      ≤ (B : ℝ) ^ ((d : ℝ) / B) * Real.exp 1 ^ ((d : ℝ) / B) :=
        mul_le_mul s2 s3 (by positivity) (by positivity)
    _ ≤ _ := by rw [s4, ← s6]; exact s5

theorem solution (ε : ℝ) (B : ℕ) (hB : Admissible ε B) (d : ℕ) :
    ((supportEdges B d).card : ℝ) ≤ (((2^B)^d : ℕ) : ℝ) ^ (2+ε/(2*B)) := by
  have hBpos : (0 : ℝ) < B := by exact_mod_cast (by have := hB.2.2.1; omega : 0 < B)
  have h1 : ((supportEdges B d).card : ℝ) ≤
      (((Finset.univ : Finset (Finset (Fin d))).filter (fun T => T.card ≤ d / B)).card : ℝ) *
        (((2^B)^d * (2^B)^d : ℕ) : ℝ) := by
    exact_mod_cast hc6_card_le B d
  refine h1.trans ?_
  have hN : (((2^B)^d : ℕ) : ℝ) = (2 : ℝ) ^ ((B : ℝ) * d) := by
    rw [Real.rpow_mul (by norm_num)]; simp [Real.rpow_natCast]
  rw [Real.rpow_add (by positivity), mul_comm, Nat.cast_mul, ← sq, Real.rpow_two]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine (hc6_tail ε B hB d).trans (le_of_eq ?_)
  rw [hN, ← Real.rpow_mul (by norm_num)]; congr 1; field_simp
