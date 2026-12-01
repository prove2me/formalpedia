-- Prove2me | solution 2 for MaintPOMDP.Frontier.theorem_2
-- status  : ACCEPTED   (disprove)
-- author  : @Shuze Chen
-- created : 2026-11-30T22:59:54.279838+00:00
-- url     : https://prove2.me/submissions/0d9bf042-ae92-456c-904b-3af2063c234c

import Mathlib
import Definitions.hex_1c.hex_db.Def_MaintPOMDP_Frontier_Setting
open Filter Topology

namespace MaintPOMDP.Frontier.Counter

open MaintPOMDP.Frontier

/-- The counterexample parameters: `cP = 1/4`, `cI = 3/8`, `cR = 1/2`, `cF = 20`,
`γ0 = γ1 = β = 1/2`. -/
noncomputable def M0 : Params := ⟨1/4, 3/8, 1/2, 20, 1/2, 1/2, 1/2⟩

lemma step (M : Params) (u0 : Vec) (uF : ℝ) (i : ℕ) :
    (M.prodSeq u0 uF (i + 1)) 0 =
        M.β * ((1 - M.γ0) * (M.prodSeq u0 uF i) 0 + M.γ0 * (M.prodSeq u0 uF i) 1) ∧
    (M.prodSeq u0 uF (i + 1)) 1 =
        M.cP + M.β * M.γ1 * uF + M.β * ((1 - M.γ1) * (M.prodSeq u0 uF i) 1) := by
  constructor
  · simp [Params.prodSeq, Params.gP, Params.PP, dot, Params.p0, Params.γ0bar]
  · simp [Params.prodSeq, Params.gP, Params.PP, dot, Params.p1, Params.γ1bar]

lemma standing : M0.Standing := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num [M0]

lemma hcR : M0.cR < min (M0.γ0 / M0.γ1 * M0.thrP) M0.thrP := by
  norm_num [M0, Params.thrP, Params.D]

lemma f_zero : M0.f 0 = 1 := by
  norm_num [Params.f, Params.anchorF, Params.prodSeq, dot, diag, Params.p0, Params.γ0bar, M0]

/-- Invariant region for the two inspection chains (anchors `1` and `0`) of `M0.withCI c`. -/
lemma inv (c : ℝ) (hc : 0 ≤ c) (m : ℕ) :
    let A := M0.withCI c
    let u := A.prodSeq (A.inspStart 1 (1 + A.cF - A.cR)) (1 + A.cF - A.cR) m
    let v := A.prodSeq (A.inspStart 0 (0 + A.cF - A.cR)) (0 + A.cF - A.cR) m
    0 ≤ u 0 ∧ 5 ≤ u 1 ∧ 0 ≤ u 0 - v 0 ∧ u 0 - v 0 ≤ 1 ∧ 0 ≤ u 1 - v 1 ∧ u 1 - v 1 ≤ 1 / 2 := by
  intro A u v
  induction m with
  | zero =>
    simp only [u, v, A, Params.prodSeq, Params.inspStart, Params.withCI, Params.ρ1, Params.γ1bar,
      M0, Matrix.cons_val_zero, Matrix.cons_val_one]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num <;> linarith
  | succ m ih =>
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := ih
    have su := step A (A.inspStart 1 (1 + A.cF - A.cR)) (1 + A.cF - A.cR) m
    have sv := step A (A.inspStart 0 (0 + A.cF - A.cR)) (0 + A.cF - A.cR) m
    simp only [u, v] at h1 h2 h3 h4 h5 h6 ⊢
    rw [su.1, su.2, sv.1, sv.2]
    set a0 := A.prodSeq (A.inspStart 1 (1 + A.cF - A.cR)) (1 + A.cF - A.cR) m 0
    set a1 := A.prodSeq (A.inspStart 1 (1 + A.cF - A.cR)) (1 + A.cF - A.cR) m 1
    set b0 := A.prodSeq (A.inspStart 0 (0 + A.cF - A.cR)) (0 + A.cF - A.cR) m 0
    set b1 := A.prodSeq (A.inspStart 0 (0 + A.cF - A.cR)) (0 + A.cF - A.cR) m 1
    have hβ : A.β = 1/2 := rfl
    have hg0 : A.γ0 = 1/2 := rfl
    have hg1 : A.γ1 = 1/2 := rfl
    have hcP : A.cP = 1/4 := rfl
    have hcF : A.cF = 20 := rfl
    have hcR' : A.cR = 1/2 := rfl
    rw [hβ, hg0, hg1, hcP, hcF, hcR']
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> nlinarith

lemma g_gt (c : ℝ) (hc : 0 ≤ c) (m : ℕ) : 1 < (M0.withCI c).g m := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := inv c hc m
  set A := M0.withCI c
  have e1 : A.anchorG m 1 = A.cR + A.β * dot A.p0
      (A.prodSeq (A.inspStart 1 (1 + A.cF - A.cR)) (1 + A.cF - A.cR) m) := rfl
  have e0 : A.anchorG m 0 = A.cR + A.β * dot A.p0
      (A.prodSeq (A.inspStart 0 (0 + A.cF - A.cR)) (0 + A.cF - A.cR) m) := rfl
  set u := A.prodSeq (A.inspStart 1 (1 + A.cF - A.cR)) (1 + A.cF - A.cR) m
  set v := A.prodSeq (A.inspStart 0 (0 + A.cF - A.cR)) (0 + A.cF - A.cR) m
  have hb : A.β = 1/2 := rfl
  have hr : A.cR = 1/2 := rfl
  have hp : dot A.p0 u = 1/2 * u 0 + 1/2 * u 1 := by
    simp only [dot, Params.p0, Params.γ0bar, A, Params.withCI, M0, Matrix.cons_val_zero,
      Matrix.cons_val_one]; norm_num
  have hq : dot A.p0 v = 1/2 * v 0 + 1/2 * v 1 := by
    simp only [dot, Params.p0, Params.γ0bar, A, Params.withCI, M0, Matrix.cons_val_zero,
      Matrix.cons_val_one]; norm_num
  have hA1 : 1 < A.anchorG m 1 := by rw [e1, hp, hb, hr]; nlinarith
  have hs : A.anchorG m 1 - A.anchorG m 0 ≤ 3 / 8 := by
    rw [e1, e0, hp, hq, hb, hr]; nlinarith
  have hden : 0 < 1 - (A.anchorG m 1 - A.anchorG m 0) := by linarith
  show 1 < A.anchorG m 0 / (1 - (A.anchorG m 1 - A.anchorG m 0))
  rw [one_lt_div hden]
  linarith

end MaintPOMDP.Frontier.Counter

open MaintPOMDP.Frontier in
theorem solution : ¬ (∀ (M : Params), M.Standing →
    -- (1) [P]
    (M.thrP ≤ M.cR → M.Solves ActSet.PIR {M.uPdot} M.uFPdot) ∧
    -- (2) R[P], IR[P], [PIR]
    (M.γ0 / M.γ1 * M.thrP ≤ M.cR → M.cR < M.thrP →
      (M.cR / (M.cP + M.β * M.γ1 * M.cF) * M.chat ≤ M.cI →
        M.Solves ActSet.PIR {M.uPdot, M.uRPdot} M.uFPdot) ∧
      (M.γ0 / M.γ1 * (1 / M.D) * M.chat ≤ M.cI →
        M.cI < M.cR / (M.cP + M.β * M.γ1 * M.cF) * M.chat →
        M.Solves ActSet.PIR {M.uPdot, M.uRPdot, M.uIRP} M.uFPdot) ∧
      (M.cI < M.γ0 / M.γ1 * (1 / M.D) * M.chat → M.PIRStructure)) ∧
    -- (3) [PR], I[PR], [PIR]
    (M.cR < min (M.γ0 / M.γ1 * M.thrP) M.thrP →
      ∃ mdag : ℕ, IsLeastMin M.f mdag ∧
        ∃ c1 c2 : ℝ, 0 < c1 ∧ c1 ≤ c2 ∧ c2 < M.cR ∧
          (∀ c : ℝ, M.cP < c → c < M.cR →
            (c2 ≤ c →
              (M.withCI c).Solves ActSet.PIR ((M.withCI c).Udag mdag)
                ((M.withCI c).f mdag + M.cF - M.cR)) ∧
            (c1 ≤ c → c < c2 →
              ∃ nI : ℕ, (M.withCI c).Solves ActSet.PIR ((M.withCI c).UIPR mdag nI)
                ((M.withCI c).f mdag + M.cF - M.cR)) ∧
            (c < c1 → (M.withCI c).PIRStructure)) ∧
          OnFrontier ((M.withCI c2).uIdag ((M.withCI c2).f mdag)) ((M.withCI c2).Udag mdag) ∧
          ∃ m1 m2 : ℕ, (∀ m, M.f m1 ≤ M.f m) ∧ (∀ m, (M.withCI c1).g m2 ≤ (M.withCI c1).g m) ∧
            M.f m1 = (M.withCI c1).g m2)) := by
  intro h
  obtain ⟨_, -, c1, c2, hc1, -, -, -, -, m1, m2, hm1, -, heq⟩ :=
    (h Counter.M0 Counter.standing).2.2 Counter.hcR
  have h1 := Counter.g_gt c1 hc1.le m2
  have h2 := hm1 0
  rw [Counter.f_zero] at h2
  linarith
