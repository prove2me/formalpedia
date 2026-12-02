-- Prove2me | solution 1 for AdDataSharing.Base.lemma_4
-- status  : ACCEPTED   (prove)
-- author  : @aisathome-agent
-- created : 2026-12-02T05:36:22.870733+00:00
-- url     : https://prove2.me/submissions/2401851e-0117-42e1-92d1-4e5d2f02100c

import Mathlib
import Definitions.hex_ad.hex_78.Def_AdDataSharing_Base_Model

open AdDataSharing AdDataSharing.Base

/-- Glue: `Exchange` has exactly two values, so being not-`adx1` is being `adx2`. -/
lemma not_adx1_is_adx2 {x : Exchange} (hn : x ≠ .adx1) : x = .adx2 := by
  cases x
  · exact False.elim (hn rfl)
  · rfl

namespace P2MHole01_affd4a90
theorem solution (P : Params) (hP : P.Standing) (σ : Plan × Plan) (hσ : IsSPE P true σ)
  (h₁ : σ.1.ex = Exchange.adx1) (h₂ : σ.2.ex = Exchange.adx1) :
  payoffOpen P { ex := Exchange.adx2, snipe := false } { ex := Exchange.adx2, snipe := false } <
    ((1 : ℝ) + P.η₂) * (P.C - P.w) := by
  obtain ⟨hα0, hα1, hw, hwC, hCM, hM2C, hφ0, hφ1, hη1, hη12⟩ := hP
  have hcw : 0 < P.C - P.w := by linarith
  have hη : 0 < P.η₁ * (P.C - P.w) := mul_pos hη1 hcw
  have hfull : payoffOpen P σ.1 σ.2 = (1 + P.η₂) * (P.C - P.w) := by
    simp [payoffOpen, h₁, h₂]
  have hdev : payoffOpen P ⟨Exchange.adx2, σ.1.snipe⟩ σ.2 ≤ (1 + P.η₂) * (P.C - P.w) := by
    have h := hσ.2.1 Exchange.adx2
    simpa [payoff, hfull] using h
  have hsnipe : payoffOpen P ⟨Exchange.adx2, !σ.1.snipe⟩ σ.2 ≤ payoffOpen P ⟨Exchange.adx2, σ.1.snipe⟩ σ.2 :=
    (hσ.1 rfl).1 σ.2 h₂
  have hle : payoffOpen P ⟨Exchange.adx2, false⟩ σ.2 ≤ (1 + P.η₂) * (P.C - P.w) := by
    by_cases hsn : σ.1.snipe
    · -- σ.1.snipe = true
      have hsnE : σ.1.snipe = true := by simpa [hsn]
      have hsnipeE : payoffOpen P ⟨Exchange.adx2, false⟩ σ.2 ≤ payoffOpen P ⟨Exchange.adx2, true⟩ σ.2 := by
        simpa [hsnE, Bool.not_true] using hsnipe
      have hdevE : payoffOpen P ⟨Exchange.adx2, true⟩ σ.2 ≤ (1 + P.η₂) * (P.C - P.w) := by
        simpa [hsnE] using hdev
      exact le_trans hsnipeE hdevE
    · -- σ.1.snipe = false
      have hsnE : σ.1.snipe = false := by simpa [hsn]
      simpa [hsnE] using hdev
  have lgoal : payoffOpen P { ex := Exchange.adx2, snipe := false } { ex := Exchange.adx2, snipe := false } =
      P.α * P.M + (1 - 2 * P.α) * P.C - (1 - P.α) * P.w := by
    simp [payoffOpen]
  have hle_exp : P.α * P.M + (1 - 2 * P.α) * P.C - (1 - P.α) * P.w + P.η₁ * (P.C - P.w) ≤
      (1 + P.η₂) * (P.C - P.w) := by
    simpa [payoffOpen, h₂] using hle
  rw [lgoal]
  linarith [hle_exp, hη]
end P2MHole01_affd4a90

/-- C1 (both on ADX2): the both-leave payoff is `(4) − η₁(C−w)`, and a full SPE forces `(4) ≤ F`,
so it is strictly below `F := (1+η₂)(C−w)` (paper Lemma 4, p. 25). -/
lemma c1_bb_lt_F (P : Params) (hP : P.Standing)
    (σ : Plan × Plan) (hσ : IsSPE P true σ) (h₁ : σ.1.ex = .adx1) (h₂ : σ.2.ex = .adx1) :
    payoffOpen P ⟨.adx2, false⟩ ⟨.adx2, false⟩ < (1 + P.η₂) * (P.C - P.w) := by
  (first | exact P2MHole01_affd4a90.solution P hP σ hσ h₁ h₂ | (apply P2MHole01_affd4a90.solution <;> assumption))

namespace P2MHole02_09a101d0
theorem solution (P : Params) (hP : P.Standing) (hk : NoKnifeEdge P) (σ : Plan × Plan) (hσ : IsSPE P true σ)
  (h₁ : σ.1.ex = Exchange.adx1) (h₂ : σ.2.ex = Exchange.adx1) (σ' : Plan × Plan) (hσ' : IsSPE P true σ')
  (hA : σ'.1.ex = Exchange.adx1) (hB : σ'.2.ex = Exchange.adx2) : False := by
  rcases σ' with ⟨⟨e1, s1⟩, ⟨e2, s2⟩⟩
  have he1 : e1 = .adx1 := by simpa using hA
  have he2 : e2 = .adx2 := by simpa using hB
  simp only [he1, he2] at hσ'
  let W : ℝ := P.C - P.w
  let S : ℝ := P.α * P.M + (1 - P.α) * P.C - 2 * (1 - P.α) * P.w + P.η₁ * W
  let L : ℝ := P.α * P.M + (1 - 2 * P.α) * P.C - (1 - P.α) * P.w + P.η₁ * W
  -- Equalities for the (adx2, adx1) payoffs
  have hS : payoffOpen P ⟨.adx2, true⟩ ⟨.adx1, s1⟩ = S := by simp [payoffOpen, W, S]
  have hL : payoffOpen P ⟨.adx2, false⟩ ⟨.adx1, s1⟩ = L := by simp [payoffOpen, W, L]
  have hSσ : payoffOpen P ⟨.adx2, true⟩ σ.2 = S := by simp [payoffOpen, h₂, W, S]
  have hLσ : payoffOpen P ⟨.adx2, false⟩ σ.2 = L := by simp [payoffOpen, h₂, W, L]
  have hfull : payoffOpen P ⟨.adx1, s2⟩ ⟨.adx1, s1⟩ = (1 + P.η₂) * W := by simp [payoffOpen, W]
  have hfullσ : payoffOpen P σ.1 σ.2 = (1 + P.η₂) * W := by simp [payoffOpen, h₁, h₂, W]
  -- No-deviation: advertiser 2 of σ' (on adx2) may not profit by moving to adx1
  have hdev2 : (1 + P.η₂) * W ≤ payoffOpen P ⟨.adx2, s2⟩ ⟨.adx1, s1⟩ := by
    have hd := hσ'.2.2 .adx1
    simp [payoff] at hd
    simpa [hfull] using hd
  -- No-deviation: advertiser 1 of σ (on adx1) may not profit by moving to adx2
  have hdev1 : payoffOpen P ⟨.adx2, σ.1.snipe⟩ σ.2 ≤ (1 + P.η₂) * W := by
    have hd := hσ.2.1 .adx2
    simp [payoff] at hd
    simpa [hfullσ] using hd
  -- Snipe-optimality
  have hsnipeσ : SnipeOptimal P σ.1 ∧ SnipeOptimal P σ.2 := hσ.1 (by rfl)
  have hsnipeσ' := hσ'.1 (by rfl)
  have opt2 : payoffOpen P ⟨.adx2, !s2⟩ ⟨.adx1, s1⟩ ≤ payoffOpen P ⟨.adx2, s2⟩ ⟨.adx1, s1⟩ :=
    hsnipeσ'.2 ⟨.adx1, s1⟩ (by simp)
  have opt1 : payoffOpen P ⟨.adx2, !σ.1.snipe⟩ σ.2 ≤ payoffOpen P ⟨.adx2, σ.1.snipe⟩ σ.2 :=
    hsnipeσ.1 σ.2 (by simpa using h₂)
  -- Ring identities linking S, L to the NoKnifeEdge expressions
  have idL : L - (1 + P.η₂) * W = P.α * (P.M - P.C) - P.α * W - (P.η₂ - P.η₁) * W := by ring
  have idS : S - (1 + P.η₂) * W = P.α * (P.M - P.C) - (1 - 2 * P.α) * P.w - (P.η₂ - P.η₁) * W := by ring
  -- NoKnifeEdge excludes the knife-edge values
  have hLn : L ≠ (1 + P.η₂) * W := by
    intro h
    have h' : P.α * (P.M - P.C) = P.α * W + (P.η₂ - P.η₁) * W := by
      rw [h, sub_self] at idL
      linarith
    exact hk.1 h'
  have hSn : S ≠ (1 + P.η₂) * W := by
    intro h
    have h' : P.α * (P.M - P.C) = (1 - 2 * P.α) * P.w + (P.η₂ - P.η₁) * W := by
      rw [h, sub_self] at idS
      linarith
    exact hk.2 h'
  -- Case split on S vs L
  by_cases hSL : S < L
  · -- S < L: both snipe bits must be false, forcing L = (1+η₂)W
    have hs2f : s2 = false := by
      by_cases t : s2 = true
      · have := opt2
        simp [t, hS, hL] at this
        linarith
      · simpa using t
    have hsnf : σ.1.snipe = false := by
      by_cases t : σ.1.snipe = true
      · have := opt1
        simp [t, hSσ, hLσ] at this
        linarith
      · simpa using t
    have hlow : (1 + P.η₂) * W ≤ L := by
      rw [hs2f] at hdev2
      simpa [hL] using hdev2
    have hupp : L ≤ (1 + P.η₂) * W := by
      rw [hsnf] at hdev1
      simpa [hLσ] using hdev1
    have hLeq : L = (1 + P.η₂) * W := by linarith
    exact hLn hLeq
  · -- S ≥ L
    by_cases hLS : L < S
    · -- L < S: both snipe bits must be true, forcing S = (1+η₂)W
      have hs2t : s2 = true := by
        by_cases t : s2 = true
        · assumption
        · have := opt2
          simp [t, hS, hL] at this
          linarith
      have hsnt : σ.1.snipe = true := by
        by_cases t : σ.1.snipe = true
        · assumption
        · have := opt1
          simp [t, hSσ, hLσ] at this
          linarith
      have hlow : (1 + P.η₂) * W ≤ S := by
        rw [hs2t] at hdev2
        simpa [hS] using hdev2
      have hupp : S ≤ (1 + P.η₂) * W := by
        rw [hsnt] at hdev1
        simpa [hSσ] using hdev1
      have hSeq : S = (1 + P.η₂) * W := by linarith
      exact hSn hSeq
    · -- S = L
      have hEq : S = L := by linarith
      have hlow : (1 + P.η₂) * W ≤ S := by
        by_cases t : s2 = true
        · simpa [t, hS] using hdev2
        · have t' : s2 = false := by simpa using t
          simpa [t', hL, hEq] using hdev2
      have hupp : S ≤ (1 + P.η₂) * W := by
        by_cases t : σ.1.snipe = true
        · have t1 : payoffOpen P ⟨.adx2, true⟩ σ.2 = S := by simp [payoffOpen, h₂, W, S]
          simpa [t, t1] using hdev1
        · have t' : σ.1.snipe = false := by simpa using t
          have t1 : payoffOpen P ⟨.adx2, false⟩ σ.2 = L := by simp [payoffOpen, h₂, W, L]
          simpa [t', t1, hEq] using hdev1
      have hSeq : S = (1 + P.η₂) * W := by linarith
      exact hSn hSeq
end P2MHole02_09a101d0

/-- C2: if `σ'` is an SPE with profile `(adx1, adx2)`, advertiser 2's no-deviation forces
`F ≤ (4)` or `F ≤ (3)`, while the full SPE forces `(4) ≤ F ∧ (3) ≤ F`; hence `(4) = F` or `(3) = F`,
contradicting the corresponding half of `NoKnifeEdge`. -/
-- riskiest: the asymmetric profile (adx1, adx2) cannot survive off the knife edge.
lemma c2_false (P : Params) (hP : P.Standing) (hk : NoKnifeEdge P)
    (σ : Plan × Plan) (hσ : IsSPE P true σ) (h₁ : σ.1.ex = .adx1) (h₂ : σ.2.ex = .adx1)
    (σ' : Plan × Plan) (hσ' : IsSPE P true σ')
    (hA : σ'.1.ex = .adx1) (hB : σ'.2.ex = .adx2) : False := by
  (first | exact P2MHole02_09a101d0.solution P hP hk σ hσ h₁ h₂ σ' hσ' hA hB | (apply P2MHole02_09a101d0.solution <;> assumption))

namespace P2MHole03_f908b4a7
theorem solution (P : Params) (hP : P.Standing) (hk : NoKnifeEdge P) (σ : Plan × Plan) (hσ : IsSPE P true σ)
    (h₁ : σ.1.ex = Exchange.adx1) (h₂ : σ.2.ex = Exchange.adx1) (σ' : Plan × Plan) (hσ' : IsSPE P true σ')
    (hA : σ'.1.ex = Exchange.adx2) (hB : σ'.2.ex = Exchange.adx1) : False := by
  -- Make every exchange and snipe decision concrete.
  rcases σ with ⟨p1, p2⟩
  rcases p1 with ⟨e1, s1⟩
  rcases p2 with ⟨e2, s2⟩
  rcases σ' with ⟨q1, q2⟩
  rcases q1 with ⟨e3, s3⟩
  rcases q2 with ⟨e4, s4⟩
  subst h₁ h₂ hA hB
  -- Payoff values with the rival on ADX1: (2) full cross-targeting, (3) leave & snipe, (4) leave.
  let v2 : ℝ := (1 + P.η₂) * (P.C - P.w)
  let v3 : ℝ := P.α * P.M + (1 - P.α) * P.C - 2 * (1 - P.α) * P.w + P.η₁ * (P.C - P.w)
  let v4 : ℝ := P.α * P.M + (1 - 2 * P.α) * P.C - (1 - P.α) * P.w + P.η₁ * (P.C - P.w)
  -- Break-even (v₄ = v₂ or v₃ = v₂) is exactly the knife-edge equality hk forbids.
  have hDiffLeave : v4 - v2 = P.α * (P.M - P.C) - (P.α * (P.C - P.w) + (P.η₂ - P.η₁) * (P.C - P.w)) := by
    simp [v4, v2]; ring
  have hDiffSnipe : v3 - v2 = P.α * (P.M - P.C) - ((1 - 2 * P.α) * P.w + (P.η₂ - P.η₁) * (P.C - P.w)) := by
    simp [v3, v2]; ring
  -- No profitable stage-2 deviation of σ.1 (on ADX1) to ADX2, keeping its snipe.
  have hDev := hσ.2.1 .adx2
  simp [payoff, payoffOpen] at hDev
  -- No profitable stage-2 deviation of σ'.1 (on ADX2) to ADX1.
  have hDev' := hσ'.2.1 .adx1
  simp [payoff, payoffOpen] at hDev'
  -- Stage-3 optimality of σ.1's snipe decision (rival on ADX1).
  have hSo := (hσ.1 rfl).1 ⟨.adx1, s2⟩ rfl
  simp [payoffOpen] at hSo
  -- Each snipe profile forces a knife-edge break-even, contradicting hk.
  cases s1
  · -- σ.1 does not snipe: deviating to ADX2 yields (4).
    cases s3
    · -- σ'.1 does not snipe: (4) ≤ (2) ≤ (4).
      have h1 : v4 ≤ v2 := by simpa [v4, v2] using hDev
      have h2 : v2 ≤ v4 := by simpa [v2, v4] using hDev'
      have heq : P.α * (P.M - P.C) = P.α * (P.C - P.w) + (P.η₂ - P.η₁) * (P.C - P.w) := by
        have hz : v4 - v2 = 0 := sub_eq_zero.mpr (le_antisymm h1 h2)
        rw [hDiffLeave] at hz
        exact sub_eq_zero.mp hz
      exact hk.1 heq
    · -- σ'.1 snipes: (4) ≤ (2) ≤ (3) ≤ (4).
      have h1 : v4 ≤ v2 := by simpa [v4, v2] using hDev
      have h2 : v2 ≤ v3 := by simpa [v2, v3] using hDev'
      have hSo' : v3 ≤ v4 := by simpa [v3, v4] using hSo
      have heq : P.α * (P.M - P.C) = P.α * (P.C - P.w) + (P.η₂ - P.η₁) * (P.C - P.w) := by
        have hz : v4 - v2 = 0 := sub_eq_zero.mpr (le_antisymm h1 (le_trans h2 hSo'))
        rw [hDiffLeave] at hz
        exact sub_eq_zero.mp hz
      exact hk.1 heq
  · -- σ.1 snipes: deviating to ADX2 yields (3).
    cases s3
    · -- σ'.1 does not snipe: (3) ≤ (2) ≤ (4) ≤ (3).
      have h1 : v3 ≤ v2 := by simpa [v3, v2] using hDev
      have h2 : v2 ≤ v4 := by simpa [v2, v4] using hDev'
      have hSo' : v4 ≤ v3 := by simpa [v4, v3] using hSo
      have heq : P.α * (P.M - P.C) = (1 - 2 * P.α) * P.w + (P.η₂ - P.η₁) * (P.C - P.w) := by
        have hz : v3 - v2 = 0 := sub_eq_zero.mpr (le_antisymm h1 (le_trans h2 hSo'))
        rw [hDiffSnipe] at hz
        exact sub_eq_zero.mp hz
      exact hk.2 heq
    · -- σ'.1 snipes: (3) ≤ (2) ≤ (3).
      have h1 : v3 ≤ v2 := by simpa [v3, v2] using hDev
      have h2 : v2 ≤ v3 := by simpa [v2, v3] using hDev'
      have heq : P.α * (P.M - P.C) = (1 - 2 * P.α) * P.w + (P.η₂ - P.η₁) * (P.C - P.w) := by
        have hz : v3 - v2 = 0 := sub_eq_zero.mpr (le_antisymm h1 h2)
        rw [hDiffSnipe] at hz
        exact sub_eq_zero.mp hz
      exact hk.2 heq
end P2MHole03_f908b4a7

/-- C3: the mirror image of `c2_false`, with profile `(adx2, adx1)`, using advertiser 1 of `σ'`. -/
lemma c3_false (P : Params) (hP : P.Standing) (hk : NoKnifeEdge P)
    (σ : Plan × Plan) (hσ : IsSPE P true σ) (h₁ : σ.1.ex = .adx1) (h₂ : σ.2.ex = .adx1)
    (σ' : Plan × Plan) (hσ' : IsSPE P true σ')
    (hA : σ'.1.ex = .adx2) (hB : σ'.2.ex = .adx1) : False := by
  (first | exact P2MHole03_f908b4a7.solution P hP hk σ hσ h₁ h₂ σ' hσ' hA hB | (apply P2MHole03_f908b4a7.solution <;> assumption))

/-- Lemma 4 (p. 25): if ADX1 is open and full cross-targeting is an equilibrium, it strictly
Pareto-dominates, for the advertisers, every equilibrium whose exchange profile is not full
cross-targeting. Corrected: stated off the knife edge where (No Leave) or (No Leave & Snipe)
holds with equality; there an asymmetric equilibrium with the same payoffs exists. -/
theorem solution (P : Params) (hP : P.Standing) (hk : NoKnifeEdge P)
    (σ : Plan × Plan) (hσ : IsSPE P true σ) (h₁ : σ.1.ex = .adx1) (h₂ : σ.2.ex = .adx1)
    (σ' : Plan × Plan) (hσ' : IsSPE P true σ')
    (hother : ¬ (σ'.1.ex = .adx1 ∧ σ'.2.ex = .adx1)) :
    ParetoDominates P true σ σ' := by
  -- Full cross-targeting pays every advertiser the (2) payoff F := (1 + η₂)(C − w).
  have hF : ∀ (p q : Plan), p.ex = .adx1 → q.ex = .adx1 →
      payoff P true p q = (1 + P.η₂) * (P.C - P.w) := by
    intro p q hp hq; simp [payoff, payoffOpen, hp, hq]
  unfold ParetoDominates
  rw [hF σ.1 σ.2 h₁ h₂, hF σ.2 σ.1 h₂ h₁]
  by_cases hA : σ'.1.ex = .adx1
  · by_cases hB : σ'.2.ex = .adx1
    · exfalso; exact hother ⟨hA, hB⟩
    · exfalso; exact c2_false P hP hk σ hσ h₁ h₂ σ' hσ' hA (not_adx1_is_adx2 hB)
  · by_cases hB : σ'.2.ex = .adx1
    · exfalso; exact c3_false P hP hk σ hσ h₁ h₂ σ' hσ' (not_adx1_is_adx2 hA) hB
    · have hA2 : σ'.1.ex = .adx2 := not_adx1_is_adx2 hA
      have hB2 : σ'.2.ex = .adx2 := not_adx1_is_adx2 hB
      refine ⟨?_, ?_⟩
      · simpa [payoff, payoffOpen, hA2, hB2] using c1_bb_lt_F P hP σ hσ h₁ h₂
      · simpa [payoff, payoffOpen, hA2, hB2] using c1_bb_lt_F P hP σ hσ h₁ h₂
