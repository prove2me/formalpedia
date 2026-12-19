-- Prove2me | solution 1 for DelegUnique.matching_pennies_unique_cce
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-18T15:15:01.970007+00:00
-- url     : https://prove2.me/submissions/d539ed95-1cce-4a81-bd4e-0e43d9e7fa97

import Mathlib
import Definitions.hex_39.hex_1b.Def_DelegUnique_CCE
import Definitions.hex_18.hex_b1.Def_DelegUnique_inducedGame
namespace DelegUnique

/-- **Games of matching-pennies type have a unique CCE** (arXiv:2602.21470v1, Section 4, pp. 23–24).
In a `2 × 2` game of matching-pennies type, the (mixed) Nash equilibrium is the unique CCE. -/
theorem _root_.solution {ι : Type*} [Fintype ι] [DecidableEq ι] {A : ι → Type*}
    [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)] (u : ι → (∀ i, A i) → ℝ)
    (hu : IsMatchingPenniesType u) :
    ∃ μ : (∀ i, A i) → ℝ, NE u = {μ} ∧ CCE u = {μ} := by
  rcases hu with ⟨hcard_i, hcard_A, ν, hν, hNE, hpos⟩
  refine ⟨productDist ν, hNE, ?_⟩
  have hμ_mem_NE : productDist ν ∈ NE u := by rw [hNE]; exact Set.mem_singleton _
  have hμ_dist : IsDist (productDist ν) := by
    refine ⟨fun a => Finset.prod_nonneg fun k _ => (hν k).1 (a k), ?_⟩
    simp only [productDist]; rw [← Fintype.prod_sum]
    exact Finset.prod_eq_one fun k _ => (hν k).2
  have hμ_CCE : productDist ν ∈ CCE u := by
    rcases hμ_mem_NE with ⟨ν', _, heq, hdev⟩
    exact ⟨hμ_dist, hdev⟩
  -- Extract the two players i ≠ j and their two actions each
  rcases Finset.card_eq_two.1 hcard_i with ⟨i, j, hij, hpair_ij⟩
  rcases Finset.card_eq_two.1 (hcard_A i) with ⟨x₀, x₁, hx, hpair_i⟩
  rcases Finset.card_eq_two.1 (hcard_A j) with ⟨y₀, y₁, hy, hpair_j⟩
  have huniv_ij : ∀ k : ι, k = i ∨ k = j := fun k => by
    have : k ∈ ({i, j} : Finset ι) := hpair_ij ▸ Finset.mem_univ k
    simpa using this
  have huniv_i : ∀ x : A i, x = x₀ ∨ x = x₁ := fun x => by
    have : x ∈ ({x₀, x₁} : Finset (A i)) := hpair_i ▸ Finset.mem_univ x
    simpa using this
  have huniv_j : ∀ y : A j, y = y₀ ∨ y = y₁ := fun y => by
    have : y ∈ ({y₀, y₁} : Finset (A j)) := hpair_j ▸ Finset.mem_univ y
    simpa using this
  -- Helper to construct a profile from (x, y)
  let mkP : A i → A j → (∀ k, A k) := fun x y k =>
    if hk : k = i then hk ▸ x
    else if hkj : k = j then hkj ▸ y
    else absurd (huniv_ij k) (by push Not; exact ⟨hk, hkj⟩)
  have hmkP_i : ∀ x y, mkP x y i = x := fun x y => by simp [mkP]
  have hmkP_j : ∀ x y, mkP x y j = y := fun x y => by simp [mkP, hij.symm]
  have hmkP_eq : ∀ a : ∀ k, A k, mkP (a i) (a j) = a := by
    intro a; ext k
    rcases huniv_ij k with rfl | rfl
    · exact hmkP_i _ _
    · exact hmkP_j _ _
  have hmkP_upd_i : ∀ x y x', Function.update (mkP x y) i x' = mkP x' y := by
    intro x y x'; ext k
    rcases huniv_ij k with rfl | rfl
    · simp [hmkP_i]
    · simp [Function.update_of_ne hij.symm, hmkP_j]
  have hmkP_upd_j : ∀ x y y', Function.update (mkP x y) j y' = mkP x y' := by
    intro x y y'; ext k
    rcases huniv_ij k with rfl | rfl
    · simp [Function.update_of_ne hij, hmkP_i]
    · simp [hmkP_j]
  -- Sum over all profiles equals sum of the 4 profiles
  have hsum4 : ∀ f : (∀ k, A k) → ℝ,
      ∑ a, f a = f (mkP x₀ y₀) + f (mkP x₀ y₁) + f (mkP x₁ y₀) + f (mkP x₁ y₁) := by
    intro f
    have hbij : (∑ a : ∀ k, A k, f a) = ∑ p : A i × A j, f (mkP p.1 p.2) := by
      let e : (∀ k, A k) ≃ A i × A j :=
        ⟨fun a => (a i, a j), fun p => mkP p.1 p.2, hmkP_eq,
          fun p => Prod.ext (hmkP_i p.1 p.2) (hmkP_j p.1 p.2)⟩
      exact Fintype.sum_equiv e _ _ (fun a => by simp [e, hmkP_eq])
    rw [hbij, Fintype.sum_prod_type, hpair_i, Finset.sum_pair hx, hpair_j,
      Finset.sum_pair hy, Finset.sum_pair hy]
    ring
  have hprod2 : ∀ (p : ∀ k, A k → ℝ) (x : A i) (y : A j),
      productDist p (mkP x y) = p i x * p j y := by
    intro p x y
    simp only [productDist, hpair_ij, Finset.prod_pair hij, hmkP_i, hmkP_j]
  -- No pure profile can be a Nash equilibrium
  have hno_pure_NE : ∀ x y, ¬ (∀ (k : ι) (b : A k),
      u k (Function.update (mkP x y) k b) ≤ u k (mkP x y)) := by
    intro x y hpure
    have hmem : pureDist (mkP x y) ∈ NE u := by
      refine ⟨fun k => pureLottery (mkP x y k), ?_, ?_, ?_⟩
      · intro k; exact ⟨fun b => by simp only [pureLottery]; split_ifs <;> norm_num, by simp [pureLottery]⟩
      · ext a
        simp only [pureDist, productDist, hpair_ij, Finset.prod_pair hij, pureLottery]
        by_cases ha : a = mkP x y
        · subst ha; simp
        · simp only [ha, ↓reduceIte]
          by_cases h1 : a i = mkP x y i
          · have h2 : a j ≠ mkP x y j := by
              intro h2; apply ha; rw [← hmkP_eq a, h1, h2, hmkP_i, hmkP_j]
            simp [h1, h2]
          · simp [h1]
      · intro k b
        simp only [devU, expU, pureDist, ite_mul, one_mul, zero_mul,
          Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        exact hpure k b
    rw [hNE, Set.mem_singleton_iff] at hmem
    -- Evaluate at a profile differing from (x, y) in first coord
    have hother : ∃ x', x' ≠ x := by
      by_cases h : x = x₀
      · exact ⟨x₁, by rw [h]; exact hx.symm⟩
      · exact ⟨x₀, Ne.symm h⟩
    rcases hother with ⟨x', hx'⟩
    have hval := congr_fun hmem (mkP x' y)
    have hne_p : mkP x' y ≠ mkP x y := by
      intro h; have := congr_fun h i; simp [hmkP_i] at this; exact hx' this
    simp only [pureDist, hne_p, ↓reduceIte, hprod2] at hval
    have hpos_p : 0 < ν i x' * ν j y := mul_pos (hpos i x') (hpos j y)
    linarith
  -- Shorthand for probabilities and payoff differences
  set r₀ := ν i x₀
  set r₁ := ν i x₁
  set q₀ := ν j y₀
  set q₁ := ν j y₁
  have hr₀ : 0 < r₀ := hpos i x₀
  have hr₁ : 0 < r₁ := hpos i x₁
  have hq₀ : 0 < q₀ := hpos j y₀
  have hq₁ : 0 < q₁ := hpos j y₁
  have hr_sum : r₀ + r₁ = 1 := by
    have := (hν i).2; rwa [hpair_i, Finset.sum_pair hx] at this
  have hq_sum : q₀ + q₁ = 1 := by
    have := (hν j).2; rwa [hpair_j, Finset.sum_pair hy] at this
  set d₁₀ := u i (mkP x₁ y₀) - u i (mkP x₀ y₀)
  set d₁₁ := u i (mkP x₁ y₁) - u i (mkP x₀ y₁)
  set d₂₀ := u j (mkP x₀ y₁) - u j (mkP x₀ y₀)
  set d₂₁ := u j (mkP x₁ y₁) - u j (mkP x₁ y₀)
  -- Indifference equations from completely mixed NE
  have hind₁ : q₀ * d₁₀ + q₁ * d₁₁ = 0 := by
    have h1 := hμ_CCE.2 i x₀
    have h2 := hμ_CCE.2 i x₁
    simp only [devU, expU, hsum4, hmkP_upd_i, hprod2] at h1 h2
    have h1' : 0 ≤ r₁ * (q₀ * d₁₀ + q₁ * d₁₁) := by linarith
    have h2' : 0 ≤ - (r₀ * (q₀ * d₁₀ + q₁ * d₁₁)) := by linarith
    nlinarith
  have hind₂ : r₀ * d₂₀ + r₁ * d₂₁ = 0 := by
    have h1 := hμ_CCE.2 j y₀
    have h2 := hμ_CCE.2 j y₁
    simp only [devU, expU, hsum4, hmkP_upd_j, hprod2] at h1 h2
    have h1' : 0 ≤ q₁ * (r₀ * d₂₀ + r₁ * d₂₁) := by linarith
    have h2' : 0 ≤ - (q₀ * (r₀ * d₂₀ + r₁ * d₂₁)) := by linarith
    nlinarith
  -- Pure NE helper
  have hcheck_pure : ∀ x y,
      u i (mkP x₀ y) ≤ u i (mkP x y) → u i (mkP x₁ y) ≤ u i (mkP x y) →
      u j (mkP x y₀) ≤ u j (mkP x y) → u j (mkP x y₁) ≤ u j (mkP x y) → False := by
    intro x y hi0 hi1 hj0 hj1
    refine hno_pure_NE x y fun k b => ?_
    rcases huniv_ij k with rfl | rfl
    · rw [hmkP_upd_i]; rcases huniv_i b with rfl | rfl <;> assumption
    · rw [hmkP_upd_j]; rcases huniv_j b with rfl | rfl <;> assumption
  have hd₁₀_ne : d₁₀ ≠ 0 := by
    intro h0
    have h1 : d₁₁ = 0 := by nlinarith
    rcases le_total (u j (mkP x₀ y₀)) (u j (mkP x₀ y₁)) with hle | hle
    · exact hcheck_pure x₀ y₁ (le_refl _) (by linarith) hle (le_refl _)
    · exact hcheck_pure x₀ y₀ (le_refl _) (by linarith) (le_refl _) hle
  have hd₂₀_ne : d₂₀ ≠ 0 := by
    intro h0
    have h1 : d₂₁ = 0 := by nlinarith
    rcases le_total (u i (mkP x₀ y₀)) (u i (mkP x₁ y₀)) with hle | hle
    · exact hcheck_pure x₁ y₀ hle (le_refl _) (le_refl _) (by linarith)
    · exact hcheck_pure x₀ y₀ (le_refl _) hle (le_refl _) (by linarith)
  -- d₁₀ and d₂₀ have opposite signs
  have hopp : (0 < d₁₀ ∧ d₂₀ < 0) ∨ (d₁₀ < 0 ∧ 0 < d₂₀) := by
    rcases lt_or_gt_of_ne hd₁₀_ne with h1 | h1 <;> rcases lt_or_gt_of_ne hd₂₀_ne with h2 | h2
    · -- both < 0 -> (x₀, y₀) is pure NE! Wait: d₁₀ < 0 => u₁(x₁,y₀) < u₁(x₀,y₀), d₂₀ < 0 => u₂(x₀,y₁) < u₂(x₀,y₀)
      exfalso; exact hcheck_pure x₀ y₀ (le_refl _) (by linarith) (le_refl _) (by linarith)
    · exact Or.inr ⟨h1, h2⟩
    · exact Or.inl ⟨h1, h2⟩
    · -- both > 0 -> d₁₁ < 0, d₂₁ < 0 -> (x₁, y₀) is pure NE!
      exfalso
      have hd₂₁_neg : d₂₁ < 0 := by nlinarith
      exact hcheck_pure x₁ y₀ (by linarith) (le_refl _) (le_refl _) (by linarith)
  -- Now prove CCE u = {productDist ν}
  ext ρ
  simp only [Set.mem_singleton_iff]
  constructor
  · intro hρ
    set p₀₀ := ρ (mkP x₀ y₀)
    set p₀₁ := ρ (mkP x₀ y₁)
    set p₁₀ := ρ (mkP x₁ y₀)
    set p₁₁ := ρ (mkP x₁ y₁)
    have hpsum : p₀₀ + p₀₁ + p₁₀ + p₁₁ = 1 := by
      have := hρ.1.2; rwa [hsum4] at this
    have hc_i0 := hρ.2 i x₀
    have hc_i1 := hρ.2 i x₁
    have hc_j0 := hρ.2 j y₀
    have hc_j1 := hρ.2 j y₁
    simp only [devU, expU, hsum4, hmkP_upd_i, hmkP_upd_j] at hc_i0 hc_i1 hc_j0 hc_j1
    have hi0' : 0 ≤ p₁₀ * d₁₀ + p₁₁ * d₁₁ := by linarith
    have hi1' : 0 ≤ -(p₀₀ * d₁₀ + p₀₁ * d₁₁) := by linarith
    have hj0' : 0 ≤ p₀₁ * d₂₀ + p₁₁ * d₂₁ := by linarith
    have hj1' : 0 ≤ -(p₀₀ * d₂₀ + p₁₀ * d₂₁) := by linarith
    have hmul_i0 : 0 ≤ d₁₀ * (q₁ * p₁₀ - q₀ * p₁₁) := by
      have h : q₁ * (p₁₀ * d₁₀ + p₁₁ * d₁₁) = d₁₀ * (q₁ * p₁₀ - q₀ * p₁₁) + p₁₁ * (q₀ * d₁₀ + q₁ * d₁₁) := by ring
      rw [hind₁, mul_zero, add_zero] at h
      have : 0 ≤ q₁ * (p₁₀ * d₁₀ + p₁₁ * d₁₁) := mul_nonneg hq₁.le hi0'
      linarith
    have hmul_i1 : 0 ≤ d₁₀ * (q₀ * p₀₁ - q₁ * p₀₀) := by
      have h : q₁ * (-(p₀₀ * d₁₀ + p₀₁ * d₁₁)) = d₁₀ * (q₀ * p₀₁ - q₁ * p₀₀) - p₀₁ * (q₀ * d₁₀ + q₁ * d₁₁) := by ring
      rw [hind₁, mul_zero, sub_zero] at h
      have : 0 ≤ q₁ * (-(p₀₀ * d₁₀ + p₀₁ * d₁₁)) := mul_nonneg hq₁.le hi1'
      linarith
    have hmul_j0 : 0 ≤ d₂₀ * (r₁ * p₀₁ - r₀ * p₁₁) := by
      have h : r₁ * (p₀₁ * d₂₀ + p₁₁ * d₂₁) = d₂₀ * (r₁ * p₀₁ - r₀ * p₁₁) + p₁₁ * (r₀ * d₂₀ + r₁ * d₂₁) := by ring
      rw [hind₂, mul_zero, add_zero] at h
      have : 0 ≤ r₁ * (p₀₁ * d₂₀ + p₁₁ * d₂₁) := mul_nonneg hr₁.le hj0'
      linarith
    have hmul_j1 : 0 ≤ d₂₀ * (r₀ * p₁₀ - r₁ * p₀₀) := by
      have h : r₁ * (-(p₀₀ * d₂₀ + p₁₀ * d₂₁)) = d₂₀ * (r₀ * p₁₀ - r₁ * p₀₀) - p₁₀ * (r₀ * d₂₀ + r₁ * d₂₁) := by ring
      rw [hind₂, mul_zero, sub_zero] at h
      have : 0 ≤ r₁ * (-(p₀₀ * d₂₀ + p₁₀ * d₂₁)) := mul_nonneg hr₁.le hj1'
      linarith
    have heqs : q₁ * p₁₀ = q₀ * p₁₁ ∧ q₁ * p₀₀ = q₀ * p₀₁ ∧ r₁ * p₀₁ = r₀ * p₁₁ ∧ r₁ * p₀₀ = r₀ * p₁₀ := by
      rcases hopp with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have e1 : q₀ * p₁₁ ≤ q₁ * p₁₀ := sub_nonneg.1 (nonneg_of_mul_nonneg_right hmul_i0 h1)
        have e2 : q₁ * p₀₀ ≤ q₀ * p₀₁ := sub_nonneg.1 (nonneg_of_mul_nonneg_right hmul_i1 h1)
        have e3 : r₁ * p₀₁ ≤ r₀ * p₁₁ := sub_nonpos.1 (nonpos_of_mul_nonneg_right hmul_j0 h2)
        have e4 : r₀ * p₁₀ ≤ r₁ * p₀₀ := sub_nonpos.1 (nonpos_of_mul_nonneg_right hmul_j1 h2)
        have c1 : r₁ * (q₁ * p₀₀) ≤ r₁ * (q₀ * p₀₁) := mul_le_mul_of_nonneg_left e2 hr₁.le
        have c2 : q₀ * (r₁ * p₀₁) ≤ q₀ * (r₀ * p₁₁) := mul_le_mul_of_nonneg_left e3 hq₀.le
        have c3 : r₀ * (q₀ * p₁₁) ≤ r₀ * (q₁ * p₁₀) := mul_le_mul_of_nonneg_left e1 hr₀.le
        have c4 : q₁ * (r₀ * p₁₀) ≤ q₁ * (r₁ * p₀₀) := mul_le_mul_of_nonneg_left e4 hq₁.le
        have eq1 : r₀ * (q₁ * p₁₀) = r₀ * (q₀ * p₁₁) := by linarith
        have eq2 : r₁ * (q₁ * p₀₀) = r₁ * (q₀ * p₀₁) := by linarith
        have eq3 : q₀ * (r₁ * p₀₁) = q₀ * (r₀ * p₁₁) := by linarith
        have eq4 : q₁ * (r₁ * p₀₀) = q₁ * (r₀ * p₁₀) := by linarith
        exact ⟨mul_left_cancel₀ hr₀.ne' eq1, mul_left_cancel₀ hr₁.ne' eq2,
          mul_left_cancel₀ hq₀.ne' eq3, mul_left_cancel₀ hq₁.ne' eq4⟩
      · have e1 : q₁ * p₁₀ ≤ q₀ * p₁₁ := sub_nonpos.1 (nonpos_of_mul_nonneg_right hmul_i0 h1)
        have e2 : q₀ * p₀₁ ≤ q₁ * p₀₀ := sub_nonpos.1 (nonpos_of_mul_nonneg_right hmul_i1 h1)
        have e3 : r₀ * p₁₁ ≤ r₁ * p₀₁ := sub_nonneg.1 (nonneg_of_mul_nonneg_right hmul_j0 h2)
        have e4 : r₁ * p₀₀ ≤ r₀ * p₁₀ := sub_nonneg.1 (nonneg_of_mul_nonneg_right hmul_j1 h2)
        have c1 : r₁ * (q₀ * p₀₁) ≤ r₁ * (q₁ * p₀₀) := mul_le_mul_of_nonneg_left e2 hr₁.le
        have c2 : q₁ * (r₁ * p₀₀) ≤ q₁ * (r₀ * p₁₀) := mul_le_mul_of_nonneg_left e4 hq₁.le
        have c3 : r₀ * (q₁ * p₁₀) ≤ r₀ * (q₀ * p₁₁) := mul_le_mul_of_nonneg_left e1 hr₀.le
        have c4 : q₀ * (r₀ * p₁₁) ≤ q₀ * (r₁ * p₀₁) := mul_le_mul_of_nonneg_left e3 hq₀.le
        have eq1 : r₀ * (q₁ * p₁₀) = r₀ * (q₀ * p₁₁) := by linarith
        have eq2 : r₁ * (q₁ * p₀₀) = r₁ * (q₀ * p₀₁) := by linarith
        have eq3 : q₀ * (r₁ * p₀₁) = q₀ * (r₀ * p₁₁) := by linarith
        have eq4 : q₁ * (r₁ * p₀₀) = q₁ * (r₀ * p₁₀) := by linarith
        exact ⟨mul_left_cancel₀ hr₀.ne' eq1, mul_left_cancel₀ hr₁.ne' eq2,
          mul_left_cancel₀ hq₀.ne' eq3, mul_left_cancel₀ hq₁.ne' eq4⟩
    rcases heqs with ⟨e1, e2, e3, e4⟩
    have hrow0 : p₀₀ + p₀₁ = r₀ := by
      have : (r₀ + r₁) * (p₀₀ + p₀₁) = r₀ * (p₀₀ + p₀₁ + p₁₀ + p₁₁) := by linarith
      rw [hr_sum, hpsum, one_mul, mul_one] at this; exact this
    have hrow1 : p₁₀ + p₁₁ = r₁ := by linarith
    have hp00 : p₀₀ = r₀ * q₀ := by
      have : (q₀ + q₁) * p₀₀ = q₀ * (p₀₀ + p₀₁) := by linarith
      rw [hq_sum, hrow0, one_mul] at this; linarith
    have hp01 : p₀₁ = r₀ * q₁ := by rw [show q₁ = 1 - q₀ by linarith]; linarith
    have hp10 : p₁₀ = r₁ * q₀ := by
      have : (q₀ + q₁) * p₁₀ = q₀ * (p₁₀ + p₁₁) := by linarith
      rw [hq_sum, hrow1, one_mul] at this; linarith
    have hp11 : p₁₁ = r₁ * q₁ := by rw [show q₁ = 1 - q₀ by linarith]; linarith
    funext a
    rw [← hmkP_eq a, hprod2]
    rcases huniv_i (a i) with hxi | hxi <;> rcases huniv_j (a j) with hyj | hyj <;> rw [hxi, hyj]
    · exact hp00
    · exact hp01
    · exact hp10
    · exact hp11
  · rintro rfl; exact hμ_CCE

end DelegUnique

