-- Prove2me | solution 1 for TwoStageMatch.Supplement.theorem_3
-- status  : ACCEPTED   (prove)
-- author  : @Iris Ye
-- created : 2026-12-07T01:07:23.398933+00:00
-- url     : https://prove2.me/submissions/d56c08cf-edb0-45e6-bd96-4f9fb1a543b0

import Mathlib
import Definitions.hex_ca.hex_9a.Def_TwoStageMatch_Supplement_Algorithm2

universe u

open TwoStageMatch
open TwoStageMatch.Supplement

/-- **Theorem 3** (Feng, Niazadeh & Saberi, arXiv:2210.11648v1, p.18; proof pp.19–24 and
§EC.6.2). For unweighted supply vertices, Algorithm 2 with `λ = 1/(e − 1)` is
`(1 − 1/e + 1/e²)`-competitive against the optimum online, i.e.
`Γ_matching(Algorithm 2, OPT_online) ≥ 1 − 1/e + 1/e² ≈ 0.7674`. For the weighted case, Algorithm 2
with `λ = 0.7` is `0.7613`-competitive against the optimum online, i.e.
`Γ_weighted-matching(Algorithm 2, OPT_online) ≥ 0.7613`.

Fix any differentiable, monotone increasing and strictly convex `g` (the function used by the
Algorithm 1 branch).
* (a) On every instance with `w_j = 1` for all `j`, every run of Algorithm 2 has
  `value(λ = 1/(e − 1)) ≥ (1 − 1/e + 1/e²) · OPT_online`.
* (b) On every instance with `w_j > 0` for all `j`, every run of Algorithm 2 has
  `value(λ = 0.7) ≥ 0.7613 · OPT_online`.

**Formalization Note.** The competitive ratio `Γ` of Definition 2 is a minimum of `ALG / OPT`
over instances; it is stated per instance (`ALG ≥ c · OPT` on every instance, which is `Γ ≥ c`
over the instances with `OPT > 0` and is trivial when `OPT = 0`), for every run. Clause (b)
assumes positive weights: Algorithm 2 runs Algorithm 1, whose program `𝒫^g` divides by `w_j`
and is undefined when some `w_j = 0`. -/
theorem solution (g : ℝ → ℝ) (hgd : Differentiable ℝ g) (hgm : Monotone g)
    (hgc : StrictConvexOn ℝ Set.univ g) :
    (∀ {D₁ D₂ S : Type u} [Fintype D₁] [Fintype D₂] [Fintype S]
      [DecidableEq D₁] [DecidableEq D₂] [DecidableEq S] (I : Instance D₁ D₂ S),
        (∀ j, I.w j = 1) → ∀ r : Run2 I g,
          (1 - 1 / Real.exp 1 + 1 / Real.exp 1 ^ 2) * optOnline I ≤
            r.value (1 / (Real.exp 1 - 1))) ∧
    (∀ {D₁ D₂ S : Type u} [Fintype D₁] [Fintype D₂] [Fintype S]
      [DecidableEq D₁] [DecidableEq D₂] [DecidableEq S] (I : Instance D₁ D₂ S),
        (∀ j, 0 < I.w j) → ∀ r : Run2 I g,
          (0.7613 : ℝ) * optOnline I ≤ r.value (7 / 10)) := by
            have credit : ∀ {S : Type u} [Fintype S] [DecidableEq S]
                (l : S → ℝ) (row : S → S → ℝ) (φ : S → ℝ) (B : Finset S),
                (∀ j k, 0 ≤ row j k) → (∀ k, 0 ≤ φ k) → (∀ k, ∑ j ∈ B, row j k ≤ l k) →
                (∀ j ∈ B, ∑ k, row j k = 1 ∧ ∀ k, 0 < row j k → φ j ≤ φ k) →
                ∑ j ∈ B, φ j ≤ ∑ k, l k * φ k := by
              intro S _ _ l row φ B hx hφ hp hk
              calc ∑ j ∈ B, φ j = ∑ j ∈ B, ∑ k, row j k * φ j := by
                    refine Finset.sum_congr rfl fun j hj => ?_
                    rw [← Finset.sum_mul, (hk j hj).1, one_mul]
                _ ≤ ∑ j ∈ B, ∑ k, row j k * φ k := by
                    refine Finset.sum_le_sum fun j hj => Finset.sum_le_sum fun k _ => ?_
                    rcases (hx j k).lt_or_eq with h | h
                    · exact mul_le_mul_of_nonneg_left ((hk j hj).2 k h) (hx _ _)
                    · rw [← h]; simp
                _ = ∑ k, (∑ j ∈ B, row j k) * φ k := by
                    rw [Finset.sum_comm]; simp [Finset.sum_mul]
                _ ≤ ∑ k, l k * φ k := Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_right (hp k) (hφ k)

            -- finishing: generic over lam c with w > 0
            have finW : ∀ {S : Type u} [Fintype S] [DecidableEq S]
                (w : S → ℝ) (l : S → ℝ) (row : S → S → ℝ) (B : Finset S) (q : S → ℝ) (OPT A G : ℝ),
                (∀ j, 0 < w j) → (∀ j, 0 ≤ l j) → (∀ j, l j ≤ 1) → (∀ j k, 0 ≤ row j k) →
                (∀ k, ∑ j ∈ B.filter (fun j => l j < 1), row j k ≤ l k) →
                (∀ j ∈ B, l j < 1 → ∑ k, row j k = 1 ∧ ∀ k, 0 < row j k →
                    w j * (1 - l j) ≤ w k * (1 - l k)) →
                (∀ j, 0 ≤ q j ∧ q j ≤ 1) → (∀ j ∈ B, q j = 0) →
                OPT ≤ ∑ j ∈ B, w j + ∑ j, w j * q j →
                ∑ j ∈ B, w j + (1 - 1 / Real.exp 1) * ∑ j, w j * q j ≤ G →
                ∑ j, w j * l j + ∑ j, w j * (1 - l j) * q j ≤ A →
                (0.7613 : ℝ) * OPT ≤ 7/10 * A + (1 - 7/10) * G := by
              intro S _ _ w l row B q OPT A G hw hl0 hl1 hx hpack hkkt hq hqB hOPT hG hA
              clear hgc hgm hgd
              set e := Real.exp 1
              set δ : ℝ := 7/10 + (1 - 7/10) * (1 - 1/e) - 0.7613 with hδ
              have he : 2.7182818283 < e := Real.exp_one_gt_d9
              have hd : 0.3 / e < 0.3 / 2.7182818283 := div_lt_div_of_pos_left (by norm_num) (by norm_num) he
              have hδ' : δ = 0.2387 - 0.3 / e := by simp only [δ]; ring
              have hδlo : (0.12833:ℝ) < δ := by
                have h0 : (0.3:ℝ) / 2.7182818283 < 0.11037 := by norm_num
                linarith only [h0, hd, hδ']
              have hδ0 : 0 ≤ δ := le_of_lt (lt_trans (by norm_num) hδlo)
              -- credit
              have hcr := credit l row (fun k => w k * (1 - l k)) (B.filter fun j => l j < 1) hx
                (fun k => mul_nonneg (hw k).le (sub_nonneg.2 (hl1 k))) hpack
                (by
                  intro j hj
                  rw [Finset.mem_filter] at hj
                  exact hkkt j hj.1 hj.2)
              have hBsplit : ∑ j ∈ B.filter (fun j => l j < 1), w j * (1 - l j) = ∑ j ∈ B, w j * (1 - l j) := by
                rw [Finset.sum_filter]
                refine Finset.sum_congr rfl fun j _ => ?_
                split_ifs with h
                · rfl
                · have : l j = 1 := le_antisymm (hl1 j) (not_lt.1 h)
                  rw [this]; ring
              rw [hBsplit] at hcr
              -- per-j bounds
              have hA' : ∑ j, w j * l j + ∑ j, w j * (1 - l j) * q j ≤ A := hA
              have key : 7/10 * A + (1 - 7/10) * G - 0.7613 * OPT ≥
                  ∑ j, w j * (7/10 * l j * (1 - q j) + δ * q j) - (0.7613 - 1 + 7/10) * ∑ j ∈ B, w j := by
                have h3 : ∑ j, w j * (7/10 * l j * (1 - q j) + δ * q j) =
                    7/10 * (∑ j, w j * l j + ∑ j, w j * (1 - l j) * q j) +
                      ((1 - 7/10) * (1 - 1/e) - 0.7613) * ∑ j, w j * q j := by
                  rw [mul_add]; simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
                  refine Finset.sum_congr rfl fun j _ => ?_
                  simp only [δ]; ring
                have e1 : ∑ j, w j * (7/10 * l j * (1 - q j) + δ * q j) - (0.7613 - 1 + 7/10) * ∑ j ∈ B, w j
                    = 7/10 * (∑ j, w j * l j + ∑ j, w j * (1 - l j) * q j)
                      + (1 - 7/10) * (∑ j ∈ B, w j + (1 - 1 / e) * ∑ j, w j * q j)
                      - 0.7613 * (∑ j ∈ B, w j + ∑ j, w j * q j) := by rw [h3]; ring
                rw [e1]; linarith only [hA', hG, hOPT]
              have hsplit : ∀ f : S → ℝ, ∑ j, f j = ∑ j ∈ B, f j + ∑ j ∈ Bᶜ, f j := fun f =>
                (Finset.sum_add_sum_compl B f).symm
              have hT : ∀ j ∈ Bᶜ, 4 * δ * (w j * (l j * (1 - l j))) ≤ w j * (7/10 * l j * (1 - q j) + δ * q j) := by
                intro j _
                have : 4 * δ * (l j * (1 - l j)) ≤ 7/10 * l j * (1 - q j) + δ * q j := by
                  have hδs : δ < 0.175 := by
                    have he2 : e < 2.7182818286 := Real.exp_one_lt_d9
                    have h1 : 0.3 / 2.7182818286 < 0.3 / e := div_lt_div_of_pos_left (by norm_num) (by positivity) he2
                    have h2 : (0.11 : ℝ) < 0.3 / 2.7182818286 := by norm_num
                    linarith only [h1, h2, hδ']
                  have a1 : 0 ≤ (1 - q j) * (l j * (7/10 - 4 * δ * (1 - l j))) :=
                    mul_nonneg (sub_nonneg.2 (hq j).2) (mul_nonneg (hl0 j) (by have h1 : δ * (1 - l j) ≤ δ := mul_le_of_le_one_right hδ0 (sub_le_self _ (hl0 j)); linarith only [h1, hδs]))
                  have a2 : 0 ≤ q j * (δ * (2 * l j - 1)^2) :=
                    mul_nonneg (hq j).1 (mul_nonneg hδ0 (sq_nonneg _))
                  linarith only [a1, a2]
                have h3 := mul_le_mul_of_nonneg_left this (hw j).le; linarith only [h3]
              have hBterm : ∀ j ∈ B, w j * (7/10 * l j * (1 - q j) + δ * q j) = w j * (7/10 * l j) := by
                intro j hj; rw [hqB j hj]; ring
              have hcr2 : ∑ j ∈ B, w j * (1 - l j) ≤ ∑ j ∈ B, l j * (w j * (1 - l j)) +
                  ∑ j ∈ Bᶜ, w j * (l j * (1 - l j)) := by
                have := hsplit (fun k => l k * (w k * (1 - l k)))
                calc _ ≤ _ := hcr
                  _ = _ := by rw [this]; congr 1; refine Finset.sum_congr rfl fun j _ => by ring
              have quad : ∀ t : ℝ, 0 ≤ 4 * δ * (1 - t)^2 + 7/10 * t - (0.7613 - 1 + 7/10) := by
                intro t
                have h1 := mul_nonneg (sub_nonneg.2 hδlo.le) (sq_nonneg (1 - t))
                have h2 := sq_nonneg (1 - t - 0.7 / 1.02664)
                linarith only [h1, h2]
              have final : 0 ≤ ∑ j, w j * (7/10 * l j * (1 - q j) + δ * q j) - (0.7613 - 1 + 7/10) * ∑ j ∈ B, w j := by
                rw [hsplit, Finset.sum_congr rfl hBterm]
                have h4 : 4 * δ * ∑ j ∈ Bᶜ, w j * (l j * (1 - l j)) ≤
                    ∑ j ∈ Bᶜ, w j * (7/10 * l j * (1 - q j) + δ * q j) := by
                  rw [Finset.mul_sum]; exact Finset.sum_le_sum hT
                have h5 : 0 ≤ ∑ j ∈ B, w j * (4 * δ * (1 - l j)^2 + 7/10 * l j - (0.7613 - 1 + 7/10)) :=
                  Finset.sum_nonneg fun j _ => mul_nonneg (hw j).le (quad _)
                have h6 : ∑ j ∈ B, w j * (4 * δ * (1 - l j)^2 + 7/10 * l j - (0.7613 - 1 + 7/10)) =
                    4 * δ * (∑ j ∈ B, w j * (1 - l j) - ∑ j ∈ B, l j * (w j * (1 - l j))) +
                    ∑ j ∈ B, w j * (7/10 * l j) - (0.7613 - 1 + 7/10) * ∑ j ∈ B, w j := by
                  simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
                  refine Finset.sum_congr rfl fun j _ => by ring
                have h8 := mul_le_mul_of_nonneg_left hcr2 (by linarith only [hδ0] : (0:ℝ) ≤ 4 * δ)
                linarith only [h4, h5, h6, h8]
              exact sub_nonneg.1 (final.trans key)
            have finU : ∀ {S : Type u} [Fintype S] [DecidableEq S]
                (w : S → ℝ) (l : S → ℝ) (row : S → S → ℝ) (B : Finset S) (q : S → ℝ) (OPT A G : ℝ),
                (∀ j, w j = 1) → (∀ j, 0 ≤ l j) → (∀ j, l j ≤ 1) → (∀ j k, 0 ≤ row j k) →
                (∀ k, ∑ j ∈ B.filter (fun j => l j < 1), row j k ≤ l k) →
                (∀ j ∈ B, l j < 1 → ∑ k, row j k = 1 ∧ ∀ k, 0 < row j k →
                    w j * (1 - l j) ≤ w k * (1 - l k)) →
                (∀ j, 0 ≤ q j ∧ q j ≤ 1) → (∀ j ∈ B, q j = 0) →
                OPT ≤ ∑ j ∈ B, w j + ∑ j, w j * q j →
                ∑ j ∈ B, w j + (1 - 1 / Real.exp 1) * ∑ j, w j * q j ≤ G →
                ∑ j, w j * l j + ∑ j, w j * (1 - l j) * q j ≤ A →
                (1 - 1 / Real.exp 1 + 1 / Real.exp 1 ^ 2) * OPT ≤
                  1 / (Real.exp 1 - 1) * A + (1 - 1 / (Real.exp 1 - 1)) * G := by
              intro S _ _ w l row B q OPT A G hw1 hl0 hl1 hx hpack hkkt hq hqB hOPT hG hA
              clear hgc hgm hgd
              set e := Real.exp 1
              have he : 2.7182818283 < e := Real.exp_one_gt_d9
              have he1 : 0 < e - 1 := by linarith only [he]
              have he0 : 0 < e := by linarith only [he]
              set lam := 1 / (e - 1) with hlam
              set c := 1 - 1 / e + 1 / e ^ 2 with hc
              set δ : ℝ := lam + (1 - lam) * (1 - 1/e) - c with hδ
              set κ : ℝ := c - 1 + lam with hκ
              have hδv : δ = 1 / (e^2 * (e - 1)) := by
                simp only [δ, lam, c]; field_simp; ring
              have hδ0 : 0 < δ := by rw [hδv]; positivity
              have hlam0 : 0 < lam := by positivity
              have hquad : ∀ t, δ - δ * t + lam * t^2 - κ * t = lam * (t - 1/e)^2 := by
                intro t; simp only [δ, κ, lam, c]; field_simp; ring
              have hLK : 0 ≤ lam - κ := by
                have : lam - κ = (e - 1) / e ^ 2 := by simp only [κ, c]; field_simp; ring
                rw [this]; positivity
              have hLKD : 0 ≤ lam - κ - δ := by
                have : lam - κ - δ = (e - 2) / (e * (e - 1)) := by
                  simp only [κ, c, δ, lam]; field_simp; ring
                rw [this]; apply div_nonneg (by linarith) (by positivity)
              have hA' : ∑ j, w j * l j + ∑ j, w j * (1 - l j) * q j ≤ A := hA
              have key : lam * A + (1 - lam) * G - c * OPT ≥
                  ∑ j, w j * (lam * l j * (1 - q j) + δ * q j) - κ * ∑ j ∈ B, w j := by
                have h3 : ∑ j, w j * (lam * l j * (1 - q j) + δ * q j) =
                    lam * (∑ j, w j * l j + ∑ j, w j * (1 - l j) * q j) +
                      ((1 - lam) * (1 - 1/e) - c) * ∑ j, w j * q j := by
                  rw [mul_add]; simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
                  refine Finset.sum_congr rfl fun j _ => ?_
                  simp only [δ]; ring
                have e1 : ∑ j, w j * (lam * l j * (1 - q j) + δ * q j) - κ * ∑ j ∈ B, w j
                    = lam * (∑ j, w j * l j + ∑ j, w j * (1 - l j) * q j)
                      + (1 - lam) * (∑ j ∈ B, w j + (1 - 1 / e) * ∑ j, w j * q j)
                      - c * (∑ j ∈ B, w j + ∑ j, w j * q j) := by rw [h3]; simp only [κ]; ring
                have hlam1 : 0 ≤ 1 - lam := by
                  rw [hlam, sub_nonneg, div_le_one he1]; linarith only [he]
                have hc0 : 0 ≤ c := by
                  have : c = 1 - 1/e + (1/e)^2 := by simp only [c]; ring
                  rw [this]; linarith only [sq_nonneg (1/e - 1/2)]
                rw [e1]; linarith only [mul_le_mul_of_nonneg_left hA' hlam0.le, mul_le_mul_of_nonneg_left hG hlam1,
                  mul_le_mul_of_nonneg_left hOPT hc0]
              set φ : S → ℝ := fun k => min lam (δ / l k) with hφ
              set ψ : S → ℝ := fun k => min (lam * l k) δ with hψ
              have hφ0 : ∀ k, 0 ≤ φ k := fun k => le_min hlam0.le (div_nonneg hδ0.le (hl0 k))
              have hlφ : ∀ k, l k * φ k = ψ k := by
                intro k
                rcases (hl0 k).lt_or_eq with h | h
                · simp only [φ, ψ]; rw [mul_min_of_nonneg _ _ h.le, mul_div_cancel₀ _ h.ne', mul_comm]
                · simp only [φ, ψ]; rw [← h]; simp [hlam0.le, hδ0.le]
              have hpos : ∀ j ∈ B, l j < 1 → 0 < l j := by
                intro j hj hlt
                obtain ⟨hs, hlev⟩ := hkkt j hj hlt
                by_contra hle
                have hz : ∀ k, row j k = 0 := by
                  intro k
                  rcases (hx j k).lt_or_eq with h | h
                  · have := hlev k h
                    rw [hw1, hw1] at this
                    have h2 : row j k ≤ l k := (Finset.single_le_sum (fun i _ => hx i k) (Finset.mem_filter.2 ⟨hj, hlt⟩)).trans (hpack k)
                    have h3 := not_lt.1 hle
                    linarith only [this, h2, h3, h]
                  · exact h.symm
                simp [hz] at hs
              have hcr := credit l row φ (B.filter fun j => l j < 1) hx hφ0 hpack
                (by
                  intro j hj
                  rw [Finset.mem_filter] at hj
                  obtain ⟨hs, hlev⟩ := hkkt j hj.1 hj.2
                  refine ⟨hs, fun k hk => ?_⟩
                  have := hlev k hk
                  rw [hw1, hw1] at this
                  have h2 : row j k ≤ l k := (Finset.single_le_sum (fun i _ => hx i k) (Finset.mem_filter.2 hj)).trans (hpack k)
                  have hlk : l k ≤ l j := by linarith only [this]
                  exact min_le_min_left _ (div_le_div_of_nonneg_left hδ0.le (lt_of_lt_of_le hk h2) hlk))
              replace hcr : ∑ j ∈ B.filter (fun j => l j < 1), φ j ≤ ∑ k, ψ k := by
                rw [← Finset.sum_congr rfl fun k _ => hlφ k]; exact hcr
              have hsplit : ∀ f : S → ℝ, ∑ j, f j = ∑ j ∈ B, f j + ∑ j ∈ Bᶜ, f j := fun f =>
                (Finset.sum_add_sum_compl B f).symm
              have hT : ∀ j ∈ Bᶜ, ψ j ≤ w j * (lam * l j * (1 - q j) + δ * q j) := by
                intro j _
                rw [hw1, one_mul]
                have h1 : ψ j ≤ lam * l j := min_le_left _ _
                have h2 : ψ j ≤ δ := min_le_right _ _
                linarith only [mul_le_mul_of_nonneg_left h1 (sub_nonneg.2 (hq j).2), mul_le_mul_of_nonneg_left h2 (hq j).1]
              have hBterm : ∀ j ∈ B, w j * (lam * l j * (1 - q j) + δ * q j) = lam * l j := by
                intro j hj; rw [hqB j hj, hw1]; ring
              have hper : ∀ j ∈ B, 0 ≤ (if l j < 1 then φ j else 0) + lam * l j - κ - ψ j := by
                intro j hj
                split_ifs with h
                · have hp0 := hpos j hj h
                  simp only [φ, ψ]
                  rcases le_or_gt (lam * l j) δ with h1 | h1
                  · rw [min_eq_left h1, min_eq_left ((le_div_iff₀ hp0).2 h1)]; linarith only [hLK]
                  · rw [min_eq_right h1.le, min_eq_right ((div_le_iff₀ hp0).2 h1.le)]
                    have := hquad (l j)
                    have h3 : 0 ≤ (δ / l j - δ + lam * l j - κ) * l j := by
                      have : (δ / l j - δ + lam * l j - κ) * l j = δ - δ * l j + lam * l j ^ 2 - κ * l j := by
                        field_simp
                      rw [this, hquad]; positivity
                    have h4 := nonneg_of_mul_nonneg_left h3 hp0
                    linarith only [h4]
                · have : l j = 1 := le_antisymm (hl1 j) (not_lt.1 h)
                  have h2 : ψ j ≤ δ := min_le_right _ _
                  rw [this]; linarith only [h2, hLKD]
              have hfil : ∑ j ∈ B.filter (fun j => l j < 1), φ j = ∑ j ∈ B, (if l j < 1 then φ j else 0) :=
                Finset.sum_filter _ _
              have final : 0 ≤ ∑ j, w j * (lam * l j * (1 - q j) + δ * q j) - κ * ∑ j ∈ B, w j := by
                rw [hsplit, Finset.sum_congr rfl hBterm]
                have h4 : ∑ j ∈ Bᶜ, ψ j ≤ ∑ j ∈ Bᶜ, w j * (lam * l j * (1 - q j) + δ * q j) :=
                  Finset.sum_le_sum hT
                have h5 := Finset.sum_nonneg hper
                have h6 : ∑ j ∈ B, w j = ∑ j ∈ B, (1:ℝ) := Finset.sum_congr rfl fun j _ => hw1 j
                have h7 := hsplit ψ
                simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib] at h5
                rw [h6]; simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at h5 ⊢
                linarith only [h4, h5, h7, hcr, hfil]
              exact sub_nonneg.1 (final.trans key)
            have aug : ∀ {U V : Type u} [Fintype U] [Fintype V] [DecidableEq U] [DecidableEq V]
                (E : U → V → Prop) (X : Finset U) (Y : Finset V) (M : Finset (U × V)),
                IsMatching E X Y M → ∃ N, IsMaxCardMatching E X Y N ∧ matchedSupply M ⊆ matchedSupply N := by
              intro U V _ _ _ _ E X Y
              have step : ∀ n : ℕ, ∀ M N : Finset (U × V), IsMatching E X Y M → IsMatching E X Y N →
                  (N \ M).card = n → M.card < N.card →
                  ∃ M', IsMatching E X Y M' ∧ M'.card = M.card + 1 ∧ matchedSupply M ⊆ matchedSupply M' := by
                intro n
                induction n with
                | zero =>
                  intro M N _ _ h0 hlt
                  rw [Finset.card_eq_zero, Finset.sdiff_eq_empty_iff_subset] at h0
                  exact absurd (Finset.card_le_card h0) (not_le.2 hlt)
                | succ n ih =>
                  intro M N hM hN hcard hlt
                  have hNinj : Set.InjOn Prod.fst (N : Set (U × V)) := fun a ha b hb h => hN.2.1 a ha b hb h
                  have hMinj : Set.InjOn Prod.fst (M : Set (U × V)) := fun a ha b hb h => hM.2.1 a ha b hb h
                  have : (M.image Prod.fst).card < (N.image Prod.fst).card := by
                    rw [Finset.card_image_of_injOn hNinj, Finset.card_image_of_injOn hMinj]; exact hlt
                  obtain ⟨u, huN, huM⟩ := Finset.exists_mem_notMem_of_card_lt_card this
                  obtain ⟨e, heN, rfl⟩ := Finset.mem_image.1 huN
                  have heM : e ∉ M := fun h => huM (Finset.mem_image_of_mem _ h)
                  have hfst : ∀ f ∈ M, f.1 ≠ e.1 := fun f hf h => huM (Finset.mem_image.2 ⟨f, hf, h⟩)
                  by_cases hj : e.2 ∈ matchedSupply M
                  · obtain ⟨f, hfM, hfj⟩ := Finset.mem_image.1 hj
                    set M'' := insert e (M.erase f)
                    have hfN : f ∉ N := fun h => hfst f hfM (by rw [hN.2.2 f h e heN hfj])
                    have hM'' : IsMatching E X Y M'' := by
                      refine ⟨?_, ?_, ?_⟩
                      · intro a ha
                        rcases Finset.mem_insert.1 ha with rfl | ha
                        · exact hN.1 a heN
                        · exact hM.1 a (Finset.mem_of_mem_erase ha)
                      · intro a ha0 b hb0 hab
                        rcases Finset.mem_insert.1 ha0 with rfl | ha <;> rcases Finset.mem_insert.1 hb0 with rfl | hb
                        · rfl
                        · exact absurd hab.symm (hfst b (Finset.mem_of_mem_erase hb))
                        · exact absurd hab (hfst a (Finset.mem_of_mem_erase ha))
                        · exact hM.2.1 a (Finset.mem_of_mem_erase ha) b (Finset.mem_of_mem_erase hb) hab
                      · intro a ha0 b hb0 hab
                        rcases Finset.mem_insert.1 ha0 with rfl | ha <;> rcases Finset.mem_insert.1 hb0 with rfl | hb
                        · rfl
                        · exfalso
                          have := hM.2.2 b (Finset.mem_of_mem_erase hb) f hfM (hab.symm.trans hfj.symm)
                          exact (Finset.ne_of_mem_erase hb) this
                        · exfalso
                          have := hM.2.2 a (Finset.mem_of_mem_erase ha) f hfM (hab.trans hfj.symm)
                          exact (Finset.ne_of_mem_erase ha) this
                        · exact hM.2.2 a (Finset.mem_of_mem_erase ha) b (Finset.mem_of_mem_erase hb) hab
                    have hc'' : M''.card = M.card := by
                      rw [Finset.card_insert_of_notMem (fun h => heM (Finset.mem_of_mem_erase h)),
                        Finset.card_erase_of_mem hfM]
                      have : 0 < M.card := Finset.card_pos.2 ⟨f, hfM⟩
                      omega
                    have hsub'' : matchedSupply M ⊆ matchedSupply M'' := by
                      intro s hs
                      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hs
                      by_cases haf : a = f
                      · subst haf; exact Finset.mem_image.2 ⟨e, Finset.mem_insert_self _ _, hfj.symm⟩
                      · exact Finset.mem_image.2 ⟨a, Finset.mem_insert_of_mem (Finset.mem_erase.2 ⟨haf, ha⟩), rfl⟩
                    have hdiff : N \ M'' = (N \ M).erase e := by
                      ext a
                      simp only [M'', Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase, not_or]
                      constructor
                      · rintro ⟨haN, hae, hb⟩
                        refine ⟨hae, haN, fun haM => hb ⟨fun h => hfN (h ▸ haN), haM⟩⟩
                      · rintro ⟨hae, haN, haM⟩
                        exact ⟨haN, hae, fun h => haM h.2⟩
                    have hcard'' : (N \ M'').card = n := by
                      rw [hdiff, Finset.card_erase_of_mem (Finset.mem_sdiff.2 ⟨heN, heM⟩), hcard]; rfl
                    obtain ⟨M', h1, h2, h3⟩ := ih M'' N hM'' hN hcard'' (by rw [hc'']; exact hlt)
                    exact ⟨M', h1, by rw [h2, hc''], hsub''.trans h3⟩
                  · refine ⟨insert e M, ⟨?_, ?_, ?_⟩, Finset.card_insert_of_notMem heM, ?_⟩
                    · intro a ha
                      rcases Finset.mem_insert.1 ha with rfl | ha
                      · exact hN.1 a heN
                      · exact hM.1 a ha
                    · intro a ha0 b hb0 hab
                      rcases Finset.mem_insert.1 ha0 with rfl | ha <;> rcases Finset.mem_insert.1 hb0 with rfl | hb
                      · rfl
                      · exact absurd hab.symm (hfst b hb)
                      · exact absurd hab (hfst a ha)
                      · exact hM.2.1 a ha b hb hab
                    · intro a ha0 b hb0 hab
                      rcases Finset.mem_insert.1 ha0 with rfl | ha <;> rcases Finset.mem_insert.1 hb0 with rfl | hb
                      · rfl
                      · exact absurd (Finset.mem_image.2 ⟨b, hb, hab.symm⟩) hj
                      · exact absurd (Finset.mem_image.2 ⟨a, ha, hab⟩) hj
                      · exact hM.2.2 a ha b hb hab
                    · intro s hs
                      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hs
                      exact Finset.mem_image.2 ⟨a, Finset.mem_insert_of_mem ha, rfl⟩
              have main : ∀ k : ℕ, ∀ M : Finset (U × V), IsMatching E X Y M →
                  Fintype.card (U × V) - M.card ≤ k →
                  ∃ N, IsMaxCardMatching E X Y N ∧ matchedSupply M ⊆ matchedSupply N := by
                intro k
                induction k with
                | zero =>
                  intro M hM hk
                  refine ⟨M, ⟨hM, fun M' _ => ?_⟩, le_rfl⟩
                  have := Finset.card_le_univ M'
                  omega
                | succ k ih =>
                  intro M hM hk
                  by_cases hmax : ∀ M', IsMatching E X Y M' → M'.card ≤ M.card
                  · exact ⟨M, ⟨hM, hmax⟩, le_rfl⟩
                  · push_neg at hmax
                    obtain ⟨N, hN, hlt⟩ := hmax
                    obtain ⟨M', h1, h2, h3⟩ := step _ M N hM hN rfl hlt
                    have := Finset.card_le_univ M'
                    obtain ⟨N', hN', hs⟩ := ih M' h1 (by omega)
                    exact ⟨N', hN', h3.trans hs⟩
              intro M hM
              exact main _ M hM le_rfl
            have kktL :
                ∀ {D₁ D₂ S : Type u} [Fintype D₁] [Fintype D₂] [Fintype S]
                  [DecidableEq D₁] [DecidableEq D₂] [DecidableEq S] (I : Instance D₁ D₂ S),
                  (∀ j, 0 < I.w j) → ∀ x, IsOptimal I g x → ∀ i j, I.E (Sum.inl i) j →
                  ∑ i', x i' j < 1 → ∑ k, x i k = 1 ∧ ∀ k, 0 < x i k →
                    I.w j * (1 - ∑ i', x i' j) ≤ I.w k * (1 - ∑ i', x i' k) := by
              have gsm : StrictMono g := by
                intro a b hab
                rcases (hgm hab.le).lt_or_eq with h | h
                · exact h
                exfalso
                have := hgc.2 (Set.mem_univ a) (Set.mem_univ b) hab.ne
                  (show (0:ℝ) < 1/2 by norm_num) (show (0:ℝ) < 1/2 by norm_num) (by norm_num)
                have h2 := hgm (show a ≤ (1/2:ℝ) • a + (1/2:ℝ) • b by simp only [smul_eq_mul]; linarith)
                simp only [smul_eq_mul] at this h2
                rw [h] at this h2; linarith
              intro D₁ D₂ S _ _ _ _ _ _ I hw x hx i j hE hl
              obtain ⟨⟨hx0, hxE, hrow, hcol⟩, hmin⟩ := hx
              have hmin' : ∀ x', IsFeasible I x' → objective I g x ≤ objective I g x' :=
                fun x' hf => hmin (show x' ∈ {x' | IsFeasible I x'} from hf)
              set l : S → ℝ := fun s => ∑ i', x i' s with hl_def
              -- generic perturbation
              let pert : ℝ → S → ℝ → D₁ → S → ℝ := fun ε k η i' s =>
                x i' s + (if i' = i ∧ s = j then ε else 0) - (if i' = i ∧ s = k then η else 0)
              have hsum : ∀ (c : ℝ) (s t : S), ∑ i' : D₁, (if i' = i ∧ s = t then c else 0) = if s = t then c else 0 := by
                intro c s t
                by_cases hs : s = t
                · simp only [hs, and_true, Finset.sum_ite_eq', Finset.mem_univ, if_true]
                · simp only [hs, and_false, if_false, Finset.sum_const_zero]
              have pcol : ∀ ε k η s, ∑ i', pert ε k η i' s =
                  l s + (if s = j then ε else 0) - (if s = k then η else 0) := by
                intro ε k η s
                simp only [pert, Finset.sum_sub_distrib, Finset.sum_add_distrib, l, hsum]
              have prow : ∀ ε k η, ∑ s, pert ε k η i s = ∑ s, x i s + ε - η := by
                intro ε k η
                simp only [pert, Finset.sum_sub_distrib, Finset.sum_add_distrib, true_and,
                  Finset.sum_ite_eq', Finset.mem_univ, if_true]
              have prow' : ∀ ε k η i', i' ≠ i → ∀ s, pert ε k η i' s = x i' s := by
                intro ε k η i' hi s; simp only [pert, hi, false_and, if_false, add_zero, sub_zero]
              have hobj : ∀ x', objective I g x' - objective I g x =
                  ∑ s, ((1 / I.w s) * g (I.w s * (1 - ∑ i', x' i' s)) -
                    (1 / I.w s) * g (I.w s * (1 - l s))) := by
                intro x'; unfold objective; rw [← Finset.sum_sub_distrib]
              constructor
              · -- saturation
                by_contra hne
                have hlt : ∑ k, x i k < 1 := lt_of_le_of_ne (hrow i) hne
                set ε := min (1 - ∑ k, x i k) (1 - l j) with hε
                have hε0 : 0 < ε := lt_min (by linarith) (by simp only [l]; linarith)
                have feas : IsFeasible I (pert ε j 0) := by
                  refine ⟨?_, ?_, ?_, ?_⟩
                  · intro i' s; simp only [pert]
                    have := hx0 i' s
                    split_ifs <;> linarith
                  · intro i' s hn
                    have h0 := hxE i' s hn
                    simp only [pert, h0]
                    by_cases h1 : i' = i ∧ s = j
                    · obtain ⟨rfl, rfl⟩ := h1; exact absurd hE hn
                    · simp only [h1, if_false]; ring
                  · intro i'
                    by_cases hi : i' = i
                    · subst hi; rw [prow]; have := min_le_left (1 - ∑ k, x i' k) (1 - l j); linarith
                    · rw [Finset.sum_congr rfl fun s _ => prow' ε j 0 i' hi s]; exact hrow i'
                  · intro s; rw [pcol]
                    by_cases hs : s = j
                    · subst hs; simp only [if_true, sub_zero]; have := min_le_right (1 - ∑ k, x i k) (1 - l s); linarith
                    · simp only [hs, if_false, add_zero, sub_zero]; exact hcol s
                have h1 := hmin' _ feas
                have h2 := hobj (pert ε j 0)
                rw [Fintype.sum_eq_single j] at h2
                · rw [pcol] at h2
                  simp only [if_true, sub_zero] at h2
                  have : g (I.w j * (1 - (l j + ε))) < g (I.w j * (1 - l j)) :=
                    gsm (by have := mul_pos (hw j) hε0; linarith)
                  have hw' : 0 < 1 / I.w j := by have := hw j; positivity
                  linarith [mul_lt_mul_of_pos_left this hw']
                · intro s hs
                  rw [pcol]; simp only [hs, if_false, add_zero, sub_zero, sub_self]
              · intro k hk
                by_contra hlev
                push_neg at hlev
                have hkj : k ≠ j := by rintro rfl; exact lt_irrefl _ hlev
                set a := I.w j * (1 - l j)
                set b := I.w k * (1 - l k)
                have hwj := hw j
                have hwk := hw k
                set ε := min (x i k) ((a - b) / (2 * (I.w j + I.w k))) with hε
                have hε0 : 0 < ε := lt_min hk (by apply div_pos <;> linarith)
                have hε1 : ε ≤ (a - b) / (2 * (I.w j + I.w k)) := min_le_right _ _
                have hε2 : ε * (2 * (I.w j + I.w k)) ≤ a - b := by
                  rwa [le_div_iff₀ (by linarith)] at hε1
                have hlk : l k ≤ 1 := hcol k
                have hb0 : 0 ≤ b := mul_nonneg hwk.le (by linarith)
                have feas : IsFeasible I (pert ε k ε) := by
                  refine ⟨?_, ?_, ?_, ?_⟩
                  · intro i' s; simp only [pert]
                    have := hx0 i' s
                    have : ε ≤ x i k := min_le_left _ _
                    split_ifs with h1 h2 h2
                    · exact absurd (h1.2.symm.trans h2.2) hkj.symm
                    · linarith
                    · obtain ⟨rfl, rfl⟩ := h2; linarith
                    · linarith
                  · intro i' s hn
                    have h0 := hxE i' s hn
                    simp only [pert, h0]
                    split_ifs with h1 h2 h2
                    · exact absurd (h1.2.symm.trans h2.2) hkj.symm
                    · obtain ⟨rfl, rfl⟩ := h1; exact absurd hE hn
                    · obtain ⟨rfl, rfl⟩ := h2; rw [h0] at hk; exact absurd hk (lt_irrefl _)
                    · simp
                  · intro i'
                    by_cases hi : i' = i
                    · subst hi; rw [prow]; linarith [hrow i']
                    · rw [Finset.sum_congr rfl fun s _ => prow' ε k ε i' hi s]; exact hrow i'
                  · intro s; rw [pcol]
                    by_cases hs : s = j
                    · subst hs; simp only [if_true, hkj, hkj.symm, if_false, sub_zero]
                      -- l s + ε ≤ 1
                      have : ε * I.w s ≤ I.w s * (1 - l s) := by
                        have := mul_pos hε0 hwk; have := mul_pos hε0 hwj; linarith
                      have h' : ε ≤ 1 - l s := le_of_mul_le_mul_left (by linarith) (hw _)
                      linarith
                    · by_cases hs' : s = k
                      · subst hs'; simp only [hs, if_false, if_true, zero_add, add_zero]; linarith [hcol s]
                      · simp only [hs, hs', if_false, add_zero, sub_zero]; exact hcol s
                have h1 := hmin' _ feas
                have h2 := hobj (pert ε k ε)
                rw [Fintype.sum_eq_add j k hkj.symm] at h2
                · rw [pcol, pcol] at h2
                  simp only [if_true, if_neg hkj, if_neg hkj.symm, sub_zero, add_zero] at h2
                  -- slopes
                  have ea : I.w j * (1 - (l j + ε)) = a - I.w j * ε := by simp only [a]; ring
                  have eb : I.w k * (1 - (l k - ε)) = b + I.w k * ε := by simp only [b]; ring
                  rw [ea, eb] at h2
                  have hb1 : b < b + I.w k * ε := by have := mul_pos hwk hε0; linarith
                  have hb2 : b + I.w k * ε < a - I.w j * ε := by have := mul_pos hwk hε0; have := mul_pos hwj hε0; linarith
                  have hb3 : a - I.w j * ε < a := by have := mul_pos hwj hε0; linarith
                  have s1 := hgc.slope_strict_mono_adjacent (Set.mem_univ _) (Set.mem_univ _) hb1 hb2
                  have s2 := hgc.slope_strict_mono_adjacent (Set.mem_univ _) (Set.mem_univ _) hb2 hb3
                  have e1 : (b + I.w k * ε - b) = I.w k * ε := by ring
                  have e2 : (a - (a - I.w j * ε)) = I.w j * ε := by ring
                  rw [e1] at s1; rw [e2] at s2
                  have s3 := s1.trans s2
                  rw [div_lt_div_iff₀ (by positivity) (by positivity)] at s3
                  have q1 : 1 / I.w j * g (a - I.w j * ε) - 1 / I.w j * g a
                      = -(g a - g (a - I.w j * ε)) * (I.w k * ε) / (I.w j * I.w k * ε) := by
                    field_simp; ring
                  have q2 : 1 / I.w k * g (b + I.w k * ε) - 1 / I.w k * g b
                      = (g (b + I.w k * ε) - g b) * (I.w j * ε) / (I.w j * I.w k * ε) := by
                    field_simp; try ring
                  rw [q1, q2, ← add_div] at h2
                  have hpos : 0 < I.w j * I.w k * ε := by positivity
                  have : (-(g a - g (a - I.w j * ε)) * (I.w k * ε) + (g (b + I.w k * ε) - g b) * (I.w j * ε))
                      / (I.w j * I.w k * ε) < 0 := by
                    apply div_neg_of_neg_of_pos _ hpos; linarith
                  linarith
                · intro s ⟨hs1, hs2⟩
                  rw [pcol]; simp only [hs1, hs2, if_false, add_zero, sub_zero, sub_self]
            have core : ∀ {D₁ D₂ S : Type u} [Fintype D₁] [Fintype D₂] [Fintype S]
                  [DecidableEq D₁] [DecidableEq D₂] [DecidableEq S] (I : Instance D₁ D₂ S),
                  (∀ j, 0 ≤ I.w j) → ∀ r : Run2 I g,
                  ∃ (row : S → S → ℝ) (B : Finset S) (q : S → ℝ),
                    (∀ j k, 0 ≤ row j k) ∧
                    (∀ k, ∑ j ∈ B, row j k ≤ ∑ i, r.alg1.x i k) ∧
                    (∀ j ∈ B, ∃ i, I.E (Sum.inl i) j ∧ ∀ k, row j k = r.alg1.x i k) ∧
                    (∀ j, 0 ≤ q j ∧ q j ≤ 1) ∧ (∀ j ∈ B, q j = 0) ∧
                    optOnline I ≤ ∑ j ∈ B, I.w j + ∑ j, I.w j * q j ∧
                    ∑ j ∈ B, I.w j + (1 - 1 / Real.exp 1) * ∑ j, I.w j * q j ≤
                      expect I (twoStageWeight I r.M₁) ∧
                    ∑ j, I.w j * (∑ i, r.alg1.x i j) + ∑ j, I.w j * (1 - ∑ i, r.alg1.x i j) * q j ≤
                      r.alg1.value := by
              intro D₁ D₂ S _ _ _ _ _ _ I hw r
              classical
              obtain ⟨hx0, hxE, hxrow, hxcol⟩ := r.alg1.x_opt.1
              obtain ⟨hρ0, hρ1, hρM, hρx⟩ := r.alg1.ρ_rounding
              set x := r.alg1.x with hxdef
              set ρ := r.alg1.ρ with hρdef
              -- probabilities
              have hP0 : ∀ A, 0 ≤ arrivalProb I A := fun A =>
                mul_nonneg (Finset.prod_nonneg fun i _ => I.π_nonneg i)
                  (Finset.prod_nonneg fun i _ => sub_nonneg.2 (I.π_le_one i))
              have hP1 : ∑ A, arrivalProb I A = 1 := by
                have := Finset.prod_add (s := (Finset.univ : Finset D₂)) (fun i => I.π i) (fun i => 1 - I.π i)
                simp only [add_sub_cancel, Finset.prod_const_one] at this
                rw [this, Finset.powerset_univ]
                refine Finset.sum_congr rfl fun A _ => ?_
                simp [arrivalProb, Finset.compl_eq_univ_sdiff]
              have hexpc : ∀ (f : Finset D₂ → ℝ) (c : ℝ), expect I (fun A => c + f A) = c + expect I f := by
                intro f c
                simp only [expect, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hP1, one_mul]
              have hexpm : ∀ (f f' : Finset D₂ → ℝ), (∀ A, f A ≤ f' A) → expect I f ≤ expect I f' := by
                intro f f' h
                exact Finset.sum_le_sum fun A _ => mul_le_mul_of_nonneg_left (h A) (hP0 A)
              -- matching facts
              have memM : ∀ {U : Type u} [Fintype U] (E : U → S → Prop) (X : Finset U) (Y : Finset S) M,
                  M ∈ matchings E X Y ↔ IsMatching E X Y M := by
                intro U _ E X Y M; simp [matchings]
              have le_mwm : ∀ {U : Type u} [Fintype U] (E : U → S → Prop) (X : Finset U) (Y : Finset S) M,
                  IsMatching E X Y M → weight I.w M ≤ maxWeightMatch E I.w X Y := by
                intro U _ E X Y M hM
                exact Finset.le_sup' (weight I.w) ((memM E X Y M).2 hM)
              have wsum : ∀ {U : Type u} (M : Finset (U × S)), weight I.w M = ∑ j, I.w j * (if j ∈ matchedSupply M then 1 else 0) := by
                intro U M
                simp [weight, mul_ite, Finset.sum_ite_mem]
              -- restriction of a matching
              have restr : ∀ {U : Type u} [Fintype U] (E : U → S → Prop) (X : Finset U) (Y Y' : Finset S) M
                  (P : S → Prop) [DecidablePred P], IsMatching E X Y M → (∀ j ∈ Y, P j → j ∈ Y') →
                  IsMatching E X Y' (M.filter fun e => P e.2) ∧
                    matchedSupply (M.filter fun e => P e.2) = (matchedSupply M).filter P := by
                intro U _ E X Y Y' M P _ hM hYY
                refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
                · intro e he
                  rw [Finset.mem_filter] at he
                  obtain ⟨h1, h2, h3⟩ := hM.1 e he.1
                  exact ⟨h1, h2, hYY _ h3 he.2⟩
                · intro a ha b hb h; exact hM.2.1 a (Finset.mem_filter.1 ha).1 b (Finset.mem_filter.1 hb).1 h
                · intro a ha b hb h; exact hM.2.2 a (Finset.mem_filter.1 ha).1 b (Finset.mem_filter.1 hb).1 h
                · ext j; simp [matchedSupply]
              -- Lipschitz
              have lip : ∀ (X : Finset (D₁ ⊕ D₂)) (Y Y' : Finset S), Y ⊆ Y' →
                  maxWeightMatch I.E I.w X Y' ≤ maxWeightMatch I.E I.w X Y + ∑ j ∈ Y' \ Y, I.w j := by
                intro X Y Y' hYY
                obtain ⟨M, hM, hMeq⟩ := Finset.exists_mem_eq_sup' (matchings_nonempty I.E X Y') (weight I.w)
                have hM' := (memM I.E X Y' M).1 hM
                obtain ⟨h1, h2⟩ := restr I.E X Y' Y M (fun j => j ∈ Y) hM' (fun j _ h => h)
                have := le_mwm I.E X Y _ h1
                unfold maxWeightMatch at this ⊢
                rw [hMeq]
                have e1 : weight I.w M = ∑ j ∈ (matchedSupply M).filter (fun j => j ∈ Y), I.w j +
                    ∑ j ∈ (matchedSupply M).filter (fun j => j ∉ Y), I.w j :=
                  (Finset.sum_filter_add_sum_filter_not _ _ _).symm
                have e2 : ∑ j ∈ (matchedSupply M).filter (fun j => j ∉ Y), I.w j ≤ ∑ j ∈ Y' \ Y, I.w j := by
                  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun j _ _ => hw j
                  intro j hj
                  rw [Finset.mem_filter] at hj
                  obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 hj.1
                  exact Finset.mem_sdiff.2 ⟨(hM'.1 e he).2.2, hj.2⟩
                have e3 : weight I.w (M.filter fun e => e.2 ∈ Y) =
                    ∑ j ∈ (matchedSupply M).filter (fun j => j ∈ Y), I.w j := by
                  unfold weight; rw [h2]
                linarith
              -- OPT matching
              obtain ⟨Ms, hMs, hOPTeq⟩ := Finset.exists_mem_eq_sup' (matchings_nonempty I.E firstStage Finset.univ)
                (fun M => weight I.w M +
                  expect I fun A => maxWeightMatch I.E I.w (secondStage A) (Finset.univ \ matchedSupply M))
              have hMsm := (memM I.E firstStage Finset.univ Ms).1 hMs
              obtain ⟨N, hNmax, hsub⟩ := aug I.E firstStage Finset.univ Ms hMsm
              set B := matchedSupply N with hBdef
              have hex : ∀ A : Finset D₂, ∃ NA ∈ matchings I.E (secondStage A) (Finset.univ \ B),
                  maxWeightMatch I.E I.w (secondStage A) (Finset.univ \ B) = weight I.w NA :=
                fun A => Finset.exists_mem_eq_sup' _ _
              choose NA hNA hNAeq using hex
              have hNAm : ∀ A, IsMatching I.E (secondStage A) (Finset.univ \ B) (NA A) :=
                fun A => (memM _ _ _ _).1 (hNA A)
              set q : S → ℝ := fun j => expect I (fun A => if j ∈ matchedSupply (NA A) then 1 else 0) with hqdef
              have hfB : expect I (fun A => maxWeightMatch I.E I.w (secondStage A) (Finset.univ \ B)) =
                  ∑ j, I.w j * q j := by
                simp only [hNAeq, wsum, expect, q, Finset.mul_sum]
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun A _ => by ring
              set row : S → S → ℝ := fun j k => ∑ i, (if (Sum.inl i, j) ∈ N then 1 else 0) * x i k with hrowdef
              have hNm := hNmax.1
              refine ⟨row, B, q, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
              · intro j k
                exact Finset.sum_nonneg fun i _ => mul_nonneg (by split_ifs <;> norm_num) (hx0 i k)
              · intro k
                simp only [row]
                rw [Finset.sum_comm]
                refine Finset.sum_le_sum fun i _ => ?_
                rw [← Finset.sum_mul]
                have hle : ∑ j ∈ B, (if (Sum.inl i, j) ∈ N then (1:ℝ) else 0) ≤ 1 := by
                  rw [Finset.sum_boole]
                  have : (B.filter fun j => (Sum.inl i, j) ∈ N).card ≤ 1 := by
                    rw [Finset.card_le_one]
                    intro a ha b hb
                    have := hNm.2.1 _ (Finset.mem_filter.1 ha).2 _ (Finset.mem_filter.1 hb).2 rfl
                    exact congrArg Prod.snd this
                  exact_mod_cast this
                have := mul_le_mul_of_nonneg_right hle (hx0 i k); linarith
              · intro j hj
                obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 hj
                obtain ⟨hE, hX, -⟩ := hNm.1 e he
                obtain ⟨i, -, hi⟩ := Finset.mem_image.1 hX
                refine ⟨i, by rw [hi]; exact hE, fun k => ?_⟩
                simp only [row]
                rw [Finset.sum_eq_single i]
                · rw [if_pos (by rw [hi]; exact he)]; ring
                · intro i' _ hi'
                  rw [if_neg]; · ring
                  intro h
                  have := hNm.2.2 _ h e he rfl
                  exact hi' (Sum.inl_injective ((congrArg Prod.fst this).trans hi.symm))
                · simp
              · intro j
                constructor
                · simp only [q, expect]
                  exact Finset.sum_nonneg fun A _ => mul_nonneg (hP0 A) (by split_ifs <;> norm_num)
                · have : q j ≤ expect I (fun _ => 1) := hexpm _ _ (fun A =>
                    show (if j ∈ matchedSupply (NA A) then (1:ℝ) else 0) ≤ 1 by split_ifs <;> norm_num)
                  rw [show expect I (fun _ => (1:ℝ)) = 1 by simp [expect, hP1]] at this; exact this
              · intro j hj
                simp only [q]
                have : ∀ A, j ∉ matchedSupply (NA A) := by
                  intro A hA
                  obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 hA
                  have := ((hNAm A).1 e he).2.2
                  exact (Finset.mem_sdiff.1 this).2 hj
                simp [this, expect]
              · -- OPT
                have hO : optOnline I = weight I.w Ms + expect I fun A =>
                    maxWeightMatch I.E I.w (secondStage A) (Finset.univ \ matchedSupply Ms) := hOPTeq
                rw [hO]
                have hY : Finset.univ \ B ⊆ Finset.univ \ matchedSupply Ms := Finset.sdiff_subset_sdiff le_rfl hsub
                have h1 := hexpm _ _ fun A => lip (secondStage A) _ _ hY
                have h2 : ∀ (f : Finset D₂ → ℝ) (c : ℝ), expect I (fun A => f A + c) = c + expect I f := by
                  intro f c; rw [← hexpc]; simp only [add_comm]
                rw [h2, hfB] at h1
                have h3 : (Finset.univ \ matchedSupply Ms) \ (Finset.univ \ B) = B \ matchedSupply Ms := by
                  ext j; simp; tauto
                rw [h3] at h1
                have h4 := Finset.sum_sdiff hsub (f := I.w)
                have h5 : weight I.w Ms = ∑ j ∈ matchedSupply Ms, I.w j := rfl
                linarith
              · -- greedy
                obtain ⟨N0, hN0max, hN0S⟩ := r.Tbar_mem
                have hM1 := r.M₁_max
                have hS1 : matchedSupply r.M₁ = Finset.univ \ r.Tbar := by
                  apply Finset.eq_of_subset_of_card_le
                  · intro j hj; obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 hj; exact (hM1.1.1 e he).2.2
                  · have hN0Y : IsMatching I.E firstStage (Finset.univ \ r.Tbar) N0 :=
                      ⟨fun e he => ⟨(hN0max.1.1 e he).1, (hN0max.1.1 e he).2.1,
                        hN0S ▸ Finset.mem_image_of_mem _ he⟩, hN0max.1.2.1, hN0max.1.2.2⟩
                    have c1 := hM1.2 N0 hN0Y
                    have c2 : (matchedSupply r.M₁).card = r.M₁.card :=
                      Finset.card_image_of_injOn (fun a ha b hb h => hM1.1.2.2 a ha b hb h)
                    have c3 : (matchedSupply N0).card = N0.card :=
                      Finset.card_image_of_injOn (fun a ha b hb h => hN0max.1.2.2 a ha b hb h)
                    rw [← hN0S, c3, c2]; exact c1
                have hdual : IsDualBase I (Finset.univ \ B) := by
                  unfold IsDualBase; rw [Finset.sdiff_sdiff_eq_self (Finset.subset_univ _)]; exact ⟨N, hNmax, rfl⟩
                have hgr := r.Tbar_greedy _ hdual
                rw [Finset.sdiff_sdiff_eq_self (Finset.subset_univ _)] at hgr
                have hG : expect I (twoStageWeight I r.M₁) = weight I.w r.M₁ + fw I r.Tbar := by
                  unfold twoStageWeight; rw [hexpc, hS1, Finset.sdiff_sdiff_eq_self (Finset.subset_univ _)]; rfl
                have hw1 : weight I.w r.M₁ = ∑ j ∈ Finset.univ \ r.Tbar, I.w j := by unfold weight; rw [hS1]
                have hfwB : fw I (Finset.univ \ B) = ∑ j, I.w j * q j := hfB
                rw [hG, hw1]; rw [hfwB] at hgr; linarith
              · -- Alg1
                have hfs : ∀ M, ρ M ≠ 0 → IsFirstStageMatching I M := hρM
                set a : Finset ((D₁ ⊕ D₂) × S) → S → ℝ := fun M j => if j ∈ matchedSupply M then 1 else 0 with ha
                set b : Finset D₂ → S → ℝ := fun A j => if j ∈ matchedSupply (NA A) then 1 else 0 with hb
                have hpt : ∀ M, ρ M ≠ 0 → ∀ A, ∑ j, I.w j * (a M j + b A j * (1 - a M j)) ≤ twoStageWeight I M A := by
                  intro M hM A
                  unfold twoStageWeight
                  obtain ⟨h1, h2⟩ := restr I.E (secondStage A) (Finset.univ \ B) (Finset.univ \ matchedSupply M) (NA A)
                    (fun j => j ∉ matchedSupply M) (hNAm A) (fun j _ h => Finset.mem_sdiff.2 ⟨Finset.mem_univ _, h⟩)
                  have h3 := le_mwm I.E _ _ _ h1
                  rw [wsum, h2] at h3
                  rw [wsum M]
                  have : ∀ j, I.w j * (a M j + b A j * (1 - a M j)) = I.w j * (if j ∈ matchedSupply M then 1 else 0) +
                      I.w j * (if j ∈ (matchedSupply (NA A)).filter (fun j => j ∉ matchedSupply M) then 1 else 0) := by
                    intro j; simp only [a, b, Finset.mem_filter]
                    by_cases h1 : j ∈ matchedSupply M <;> by_cases h2 : j ∈ matchedSupply (NA A) <;> simp [h1, h2]
                  rw [Finset.sum_congr rfl fun j _ => this j, Finset.sum_add_distrib]
                  linarith
                have hl' : ∀ j, ∑ M, ρ M * a M j = ∑ i, x i j := by
                  intro j
                  have step1 : ∀ M, ρ M * a M j = ρ M * ∑ i, (if (Sum.inl i, j) ∈ M then 1 else 0) := by
                    intro M
                    by_cases hM : ρ M = 0
                    · simp [hM]
                    congr 1
                    have hm := hfs M hM
                    simp only [a]
                    split_ifs with hj
                    · obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 hj
                      obtain ⟨hE, hX, -⟩ := hm.1 e he
                      obtain ⟨i, -, hi⟩ := Finset.mem_image.1 hX
                      rw [Finset.sum_eq_single i]
                      · rw [if_pos (by rw [hi]; exact he)]
                      · intro i' _ hi'; rw [if_neg]; intro h
                        have := hm.2.2 _ h e he rfl
                        exact hi' (Sum.inl_injective ((congrArg Prod.fst this).trans hi.symm))
                      · simp
                    · symm; apply Finset.sum_eq_zero; intro i _; rw [if_neg]; intro h
                      exact hj (Finset.mem_image_of_mem Prod.snd h)
                  rw [Finset.sum_congr rfl fun M _ => step1 M]
                  simp only [Finset.mul_sum]
                  rw [Finset.sum_comm]
                  refine Finset.sum_congr rfl fun i _ => ?_
                  by_cases hE : I.E (Sum.inl i) j
                  · rw [← hρx i j hE, Finset.sum_filter]; refine Finset.sum_congr rfl fun M _ => by split_ifs <;> simp
                  · rw [hxE i j hE]; apply Finset.sum_eq_zero; intro M _
                    by_cases hM : ρ M = 0
                    · simp [hM]
                    · rw [if_neg]; · simp
                      intro h; exact hE ((hfs M hM).1 _ h).1
                unfold Run.value
                calc ∑ j, I.w j * ∑ i, x i j + ∑ j, I.w j * (1 - ∑ i, x i j) * q j
                    = ∑ j, (I.w j * ((∑ M, ρ M * a M j) * (∑ A, arrivalProb I A)) +
                        I.w j * ((∑ M, ρ M * (1 - a M j)) * (∑ A, arrivalProb I A * b A j))) := by
                      rw [← Finset.sum_add_distrib]
                      refine Finset.sum_congr rfl fun j _ => ?_
                      have e1 : ∑ M, ρ M * (1 - a M j) = 1 - ∑ i, x i j := by
                        simp only [mul_sub, mul_one, Finset.sum_sub_distrib]; rw [hl' j]
                        rw [show ∑ M, ρ M = 1 from hρ1]
                      rw [e1, hl' j, hP1]; simp only [q, expect]; ring
                  _ = ∑ j, ∑ M, ∑ A, ρ M * arrivalProb I A * (I.w j * (a M j + b A j * (1 - a M j))) := by
                      refine Finset.sum_congr rfl fun j _ => ?_
                      rw [Finset.sum_mul_sum, Finset.sum_mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
                      refine Finset.sum_congr rfl fun M _ => ?_
                      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
                      refine Finset.sum_congr rfl fun A _ => by ring
                  _ = ∑ M, ∑ A, ρ M * arrivalProb I A * ∑ j, I.w j * (a M j + b A j * (1 - a M j)) := by
                      rw [Finset.sum_comm]
                      refine Finset.sum_congr rfl fun M _ => ?_
                      rw [Finset.sum_comm]
                      refine Finset.sum_congr rfl fun A _ => by rw [Finset.mul_sum]
                  _ ≤ ∑ M, ρ M * expect I (twoStageWeight I M) := by
                      refine Finset.sum_le_sum fun M _ => ?_
                      unfold expect; rw [Finset.mul_sum]
                      refine Finset.sum_le_sum fun A _ => ?_
                      by_cases hM : ρ M = 0
                      · simp [hM]
                      · rw [mul_assoc]
                        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hpt M hM A) (hP0 A)) (hρ0 M)
            refine ⟨?_, ?_⟩
            · intro D₁ D₂ S _ _ _ _ _ _ I hw1 r
              have hwpos : ∀ j, 0 < I.w j := fun j => by rw [hw1]; norm_num
              obtain ⟨row, B, q, hrow0, hpack, hpart, hq, hqB, hOPT, hG, hA⟩ := core I (fun j => (hwpos j).le) r
              unfold Run2.value
              exact finU I.w (fun j => ∑ i, r.alg1.x i j) row B q (optOnline I) r.alg1.value _ hw1
                (fun j => Finset.sum_nonneg fun i _ => r.alg1.x_opt.1.1 i j) (fun j => r.alg1.x_opt.1.2.2.2 j) hrow0
                (fun k => (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                  fun j _ _ => hrow0 j k).trans (hpack k))
                (by
                  intro j hj hl
                  obtain ⟨i, hE, hrowi⟩ := hpart j hj
                  simp only [hrowi]
                  exact kktL I hwpos r.alg1.x r.alg1.x_opt i j hE hl)
                hq hqB hOPT hG hA
            · intro D₁ D₂ S _ _ _ _ _ _ I hwpos r
              obtain ⟨row, B, q, hrow0, hpack, hpart, hq, hqB, hOPT, hG, hA⟩ := core I (fun j => (hwpos j).le) r
              unfold Run2.value
              exact finW I.w (fun j => ∑ i, r.alg1.x i j) row B q (optOnline I) r.alg1.value _ hwpos
                (fun j => Finset.sum_nonneg fun i _ => r.alg1.x_opt.1.1 i j) (fun j => r.alg1.x_opt.1.2.2.2 j) hrow0
                (fun k => (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                  fun j _ _ => hrow0 j k).trans (hpack k))
                (by
                  intro j hj hl
                  obtain ⟨i, hE, hrowi⟩ := hpart j hj
                  simp only [hrowi]
                  exact kktL I hwpos r.alg1.x r.alg1.x_opt i j hE hl)
                hq hqB hOPT hG hA
