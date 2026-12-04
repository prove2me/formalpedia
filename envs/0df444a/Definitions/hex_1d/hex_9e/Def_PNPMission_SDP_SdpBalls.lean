-- Prove2me | Definitions.hex_1d.hex_9e.Def_PNPMission_SDP_SdpBalls
-- name    : PNPMission_SDP_SdpBalls
-- status  : Definition
-- author  : @Frank Vega
-- created : 2026-12-03T13:21:31.184362+00:00
-- url     : https://prove2.me/theorems/1d9eae70-55e5-5f71-87ae-350f732a08be
-- title:
--   SDP solver work: Sdp Balls
-- statement:
--   Part of the formalization toward `PNPMission.bhpz_sdp_solver` (solving the basic semidefinite relaxation of MAX NAE-3SAT): a module of definitions together with their proved supporting lemmas, uploaded unchanged from the mission's Lean code (`Theorems/Lemmas/SdpBalls.lean`).
--
--   Inner and outer boxes for the weak feasible set of the basic relaxation.
--   The weak feasible set is the set of symmetric rational matrices `G` with unit diagonal accepted
--   by `weakCheck`: `G + 10⁻⁵·I` is positive semidefinite and the four local inequalities of every
--   clause hold with slack `10⁻⁵` on the canonical lift of `G` to the literal occurrences.
--   * Outer box (`weakCheck_offDiag_bound`): every accepted matrix has all entries in
--     `[-(1 + 10⁻⁵), 1 + 10⁻⁵]`. The proof evaluates the quadratic form of `G + 10⁻⁵·I` on
--     `e_i + e_j` and on `e_i - e_j`.
--   * Inner box (`weakCheck_of_near_identity`): on instances with clauses on distinct variables,
--     every symmetric matrix with unit diagonal whose off-diagonal entries lie in `[-r, r]`, with
--     `0 ≤ r`, `3m·r ≤ 1` and `3r ≤ 1`, is accepted. Positive semidefiniteness follows from the
--     lower bound `(1 + r - r·n)·‖x‖² ≤ xᵀGx` (`quad_lower`), and every clause correlation lies in
--     `[-r, r]` because the three variables of a clause have distinct canonical indices.
--   * In the affine chart of `SdpAffineChart.lean`, every parameter matrix with entries in `[-r, r]`
--     is accepted (`chart_weakCheck`), in particular for `r = 1/(3m + 3)` (`chart_weakCheck_radius`),
--     and every accepted chart point has entries in `[-(1 + 10⁻⁵), 1 + 10⁻⁵]`
--     (`chart_weakCheck_bound`).
--   This file asserts nothing about an optimizer or a machine.
-- source:
--   https://github.com/frankvegadelgado/pnp/blob/p-versus-np/prove2me/mission_goal/Theorems/Lemmas/SdpBalls.lean; repository https://github.com/frankvegadelgado/pnp, branch p-versus-np

/-
Inner and outer boxes for the weak feasible set of the basic relaxation.

The weak feasible set is the set of symmetric rational matrices `G` with unit diagonal accepted
by `weakCheck`: `G + 10⁻⁵·I` is positive semidefinite and the four local inequalities of every
clause hold with slack `10⁻⁵` on the canonical lift of `G` to the literal occurrences.

* Outer box (`weakCheck_offDiag_bound`): every accepted matrix has all entries in
  `[-(1 + 10⁻⁵), 1 + 10⁻⁵]`. The proof evaluates the quadratic form of `G + 10⁻⁵·I` on
  `e_i + e_j` and on `e_i - e_j`.
* Inner box (`weakCheck_of_near_identity`): on instances with clauses on distinct variables,
  every symmetric matrix with unit diagonal whose off-diagonal entries lie in `[-r, r]`, with
  `0 ≤ r`, `3m·r ≤ 1` and `3r ≤ 1`, is accepted. Positive semidefiniteness follows from the
  lower bound `(1 + r - r·n)·‖x‖² ≤ xᵀGx` (`quad_lower`), and every clause correlation lies in
  `[-r, r]` because the three variables of a clause have distinct canonical indices.
* In the affine chart of `SdpAffineChart.lean`, every parameter matrix with entries in `[-r, r]`
  is accepted (`chart_weakCheck`), in particular for `r = 1/(3m + 3)` (`chart_weakCheck_radius`),
  and every accepted chart point has entries in `[-(1 + 10⁻⁵), 1 + 10⁻⁵]`
  (`chart_weakCheck_bound`).

This file asserts nothing about an optimizer or a machine.
-/
import Definitions.hex_b7.hex_16.Def_PNPMission_SDP_SdpAffineChart

open PNP.Gadget PNP.Semantics
open PNPMission.RationalPsd

namespace PNPMission.BHPZLink.SdpRepair

/-! ### Quadratic form on two coordinates -/

/-- The vector with value `1` at `i`, value `s` at `j` and `0` elsewhere. -/
def twoPoint {n : ℕ} (i j : Fin n) (s : ℚ) : Fin n → ℚ :=
  fun k => if k = i then 1 else if k = j then s else 0

theorem twoPoint_zero {n : ℕ} (i j : Fin n) (s : ℚ) (k : Fin n) (hk : k ≠ i ∧ k ≠ j) :
    twoPoint i j s k = 0 := by
  simp [twoPoint, hk.1, hk.2]

theorem twoPoint_left {n : ℕ} (i j : Fin n) (s : ℚ) : twoPoint i j s i = 1 := by
  simp [twoPoint]

theorem twoPoint_right {n : ℕ} (i j : Fin n) (hij : i ≠ j) (s : ℚ) : twoPoint i j s j = s := by
  simp [twoPoint, Ne.symm hij]

theorem quad_twoPoint {n : ℕ} (A : Matrix (Fin n) (Fin n) ℚ) (i j : Fin n) (hij : i ≠ j)
    (s : ℚ) : quad A (twoPoint i j s) = A i i + s * A i j + s * A j i + s ^ 2 * A j j := by
  have hrow : ∀ a : Fin n, ∑ b, A a b * twoPoint i j s b = A a i + A a j * s := by
    intro a
    rw [Fintype.sum_eq_add i j hij]
    · simp only [twoPoint_left, twoPoint_right i j hij]
      ring
    · intro b hb
      simp [twoPoint_zero i j s b hb]
  unfold quad
  rw [Fintype.sum_eq_add i j hij]
  · simp only [twoPoint_left, twoPoint_right i j hij, hrow]
    ring
  · intro a ha
    simp [twoPoint_zero i j s a ha]

theorem sumSq_twoPoint {n : ℕ} (i j : Fin n) (hij : i ≠ j) (s : ℚ) :
    ∑ k, twoPoint i j s k ^ 2 = 1 + s ^ 2 := by
  rw [Fintype.sum_eq_add i j hij]
  · simp only [twoPoint_left, twoPoint_right i j hij]
    ring
  · intro k hk
    simp [twoPoint_zero i j s k hk]

/-! ### Outer box -/

/-- Every matrix accepted by the weak check has all entries in `[-(1 + 10⁻⁵), 1 + 10⁻⁵]`. -/
theorem weakCheck_offDiag_bound {m : ℕ} (Ψ : Fin m → Clause ℕ)
    (G : Matrix (Fin (3 * m)) (Fin (3 * m)) ℚ) (hs : ∀ i j, G i j = G j i)
    (hc : weakCheck Ψ G hs = true) (i j : Fin (3 * m)) :
    |G i j| ≤ 1 + 1 / 100000 := by
  obtain ⟨hdiag, -, hpsd⟩ := (weakCheck_iff Ψ G hs).mp hc
  by_cases hij : i = j
  · subst hij
    rw [hdiag]
    norm_num
  have hcast : ((1 / 100000 : ℚ) : ℝ) = (1 / 100000 : ℝ) := by norm_num
  have hR : RationalPSD (shift G (1 / 100000)) := by
    apply rationalPSD_of_realPSD
    rw [cast_shift, hcast]
    exact hpsd
  have key : ∀ s : ℚ, s ^ 2 = 1 → 0 ≤ 2 + 2 * s * G i j + 2 / 100000 := by
    intro s hs2
    have h := hR (twoPoint i j s)
    rw [quad_shift, quad_twoPoint G i j hij s, sumSq_twoPoint i j hij s, hdiag i, hdiag j,
      hs j i, hs2] at h
    linarith
  have h1 := key 1 (by norm_num)
  have h2 := key (-1) (by norm_num)
  rw [abs_le]
  constructor <;> linarith

/-! ### Inner box -/

/-- The termwise lower bound used for matrices close to the identity. -/
def lowerTerm {n : ℕ} (x : Fin n → ℚ) (r : ℚ) (i j : Fin n) : ℚ :=
  (if i = j then (1 + r) * x i ^ 2 else 0) - r / 2 * x i ^ 2 - r / 2 * x j ^ 2

theorem sum_lowerTerm {n : ℕ} (x : Fin n → ℚ) (r : ℚ) :
    ∑ i, ∑ j, lowerTerm x r i j = (1 + r - r * n) * ∑ i, x i ^ 2 := by
  have hrow : ∀ i, ∑ j, lowerTerm x r i j =
      (1 + r) * x i ^ 2 - (n : ℚ) * (r / 2 * x i ^ 2) - ∑ j, r / 2 * x j ^ 2 := by
    intro i
    unfold lowerTerm
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib,
      Finset.sum_ite_eq_of_mem _ _ _ (Finset.mem_univ i), Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
  rw [Finset.sum_congr rfl (fun i _ => hrow i)]
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, ← Finset.mul_sum]
  ring

theorem lowerTerm_le {n : ℕ} (G : Matrix (Fin n) (Fin n) ℚ) (r : ℚ) (hr : 0 ≤ r)
    (hdiag : ∀ i, G i i = 1) (hoff : ∀ i j, i ≠ j → |G i j| ≤ r) (x : Fin n → ℚ)
    (i j : Fin n) : lowerTerm x r i j ≤ x i * (G i j * x j) := by
  unfold lowerTerm
  by_cases h : i = j
  · subst h
    rw [if_pos rfl, hdiag]
    nlinarith [sq_nonneg (x i)]
  · rw [if_neg h]
    have hb := abs_le.mp (hoff i j h)
    rcases le_total 0 (x i * x j) with hp | hp
    · have h' := mul_le_mul_of_nonneg_right hb.1 hp
      nlinarith [mul_nonneg hr (sq_nonneg (x i - x j))]
    · have h' := mul_le_mul_of_nonpos_right hb.2 hp
      nlinarith [mul_nonneg hr (sq_nonneg (x i + x j))]

/-- A symmetric matrix with unit diagonal and off-diagonal entries in `[-r, r]` satisfies
`(1 + r - r·n)·‖x‖² ≤ xᵀGx`. -/
theorem quad_lower {n : ℕ} (G : Matrix (Fin n) (Fin n) ℚ) (r : ℚ) (hr : 0 ≤ r)
    (hdiag : ∀ i, G i i = 1) (hoff : ∀ i j, i ≠ j → |G i j| ≤ r) (x : Fin n → ℚ) :
    (1 + r - r * n) * ∑ i, x i ^ 2 ≤ quad G x := by
  have hq : quad G x = ∑ i, ∑ j, x i * (G i j * x j) := by
    unfold quad
    simp only [Finset.mul_sum]
  rw [hq, ← sum_lowerTerm x r]
  exact Finset.sum_le_sum (fun i _ => Finset.sum_le_sum
    (fun j _ => lowerTerm_le G r hr hdiag hoff x i j))

theorem occCorr_bound {N : ℕ} (X : Matrix (Fin N) (Fin N) ℚ) (p : ℕ) (s : Bool) (q : ℕ)
    (t : Bool) (r : ℚ) (h : |PNPMission.BHPZLink.ext X p q| ≤ r) :
    |occCorr X p s q t| ≤ r := by
  unfold occCorr
  split_ifs <;> simpa [abs_neg] using h

theorem ext_canonical_bound {m : ℕ} (Ψ : Fin m → Clause ℕ)
    (G : Matrix (Fin (3 * m)) (Fin (3 * m)) ℚ) (r : ℚ)
    (hoff : ∀ i j, i ≠ j → |G i j| ≤ r) (p q : ℕ) (hp : p < 3 * m) (hq : q < 3 * m)
    (hn : (occVars Ψ).getD p 0 ≠ (occVars Ψ).getD q 0) :
    |PNPMission.BHPZLink.ext (G.submatrix (canonicalIndex Ψ) (canonicalIndex Ψ)) p q| ≤ r := by
  unfold PNPMission.BHPZLink.ext
  simp only [dif_pos (And.intro hp hq)]
  show |G (canonicalIndex Ψ ⟨p, hp⟩) (canonicalIndex Ψ ⟨q, hq⟩)| ≤ r
  apply hoff
  intro h
  exact hn ((canonicalIndex_eq_iff Ψ ⟨p, hp⟩ ⟨q, hq⟩).mp h)

/-- On instances with clauses on distinct variables, every symmetric matrix with unit diagonal
and off-diagonal entries in `[-r, r]` is accepted by the weak check when `3m·r ≤ 1` and
`3r ≤ 1`. -/
theorem weakCheck_of_near_identity {m : ℕ} (Ψ : Fin m → Clause ℕ) (hd : ∀ i, Distinct (Ψ i))
    (G : Matrix (Fin (3 * m)) (Fin (3 * m)) ℚ) (hs : ∀ i j, G i j = G j i)
    (hdiag : ∀ i, G i i = 1) (r : ℚ) (hr : 0 ≤ r) (hoff : ∀ i j, i ≠ j → |G i j| ≤ r)
    (hrn : 3 * (m : ℚ) * r ≤ 1) (hr3 : 3 * r ≤ 1) :
    weakCheck Ψ G hs = true := by
  apply (weakCheck_iff Ψ G hs).mpr
  refine ⟨hdiag, ?_, ?_⟩
  · intro i
    have hi := i.isLt
    obtain ⟨n0, n1, n2⟩ := occName Ψ i
    obtain ⟨d01, d02, d12⟩ := hd i
    have h0 : 3 * i.val < 3 * m := by omega
    have h1 : 3 * i.val + 1 < 3 * m := by omega
    have h2 : 3 * i.val + 2 < 3 * m := by omega
    have hA : |corrA (G.submatrix (canonicalIndex Ψ) (canonicalIndex Ψ)) i.val (Ψ i)| ≤ r :=
      occCorr_bound _ _ _ _ _ r
        (ext_canonical_bound Ψ G r hoff _ _ h0 h1 (by rw [n0, n1]; exact d01))
    have hB : |corrB (G.submatrix (canonicalIndex Ψ) (canonicalIndex Ψ)) i.val (Ψ i)| ≤ r :=
      occCorr_bound _ _ _ _ _ r
        (ext_canonical_bound Ψ G r hoff _ _ h1 h2 (by rw [n1, n2]; exact d12))
    have hD : |corrD (G.submatrix (canonicalIndex Ψ) (canonicalIndex Ψ)) i.val (Ψ i)| ≤ r :=
      occCorr_bound _ _ _ _ _ r
        (ext_canonical_bound Ψ G r hoff _ _ h2 h0
          (by rw [n2, n0]; exact fun h => d02 h.symm))
    obtain ⟨a1, a2⟩ := abs_le.mp hA
    obtain ⟨b1, b2⟩ := abs_le.mp hB
    obtain ⟨c1, c2⟩ := abs_le.mp hD
    unfold SlackLocal
    refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
  · have hR : RationalPSD (shift G (1 / 100000)) := by
      intro x
      rw [quad_shift]
      have h := quad_lower G r hr hdiag hoff x
      have hS : 0 ≤ ∑ k, x k ^ 2 := Finset.sum_nonneg (fun k _ => sq_nonneg (x k))
      have hn : ((3 * m : ℕ) : ℚ) = 3 * (m : ℚ) := by norm_num
      rw [hn] at h
      have hc : 0 ≤ 1 + r - r * (3 * (m : ℚ)) := by linarith
      nlinarith [mul_nonneg hc hS]
    have hreal := realPSD_of_rationalPSD _ (shift_symmetric G hs _) hR
    have hcast : ((1 / 100000 : ℚ) : ℝ) = (1 / 100000 : ℝ) := by norm_num
    rw [cast_shift, hcast] at hreal
    exact hreal

/-! ### The boxes in the affine chart -/

theorem chart_offDiag_bound {n : ℕ} (U : Matrix (Fin n) (Fin n) ℚ) (r : ℚ)
    (hU : ∀ i j, |U i j| ≤ r) (i j : Fin n) (hij : i ≠ j) : |chart U i j| ≤ r := by
  have e : chart U i j = (U i j + U j i) / 2 := if_neg hij
  rw [e, abs_le]
  have h1 := abs_le.mp (hU i j)
  have h2 := abs_le.mp (hU j i)
  constructor <;> linarith

/-- Inner box in the chart: every parameter matrix with entries in `[-r, r]` is accepted. -/
theorem chart_weakCheck {m : ℕ} (Ψ : Fin m → Clause ℕ) (hd : ∀ i, Distinct (Ψ i))
    (U : Matrix (Fin (3 * m)) (Fin (3 * m)) ℚ) (r : ℚ) (hr : 0 ≤ r)
    (hrn : 3 * (m : ℚ) * r ≤ 1) (hr3 : 3 * r ≤ 1) (hU : ∀ i j, |U i j| ≤ r) :
    weakCheck Ψ (chart U) (chart_symmetric U) = true :=
  weakCheck_of_near_identity Ψ hd (chart U) (chart_symmetric U) (chart_diagonal U) r hr
    (fun i j h => chart_offDiag_bound U r hU i j h) hrn hr3

/-- The radius `1/(3m + 3)` meets the conditions of the inner box. -/
theorem inner_radius (m : ℕ) :
    0 ≤ (1 / (3 * (m : ℚ) + 3)) ∧ 3 * (m : ℚ) * (1 / (3 * (m : ℚ) + 3)) ≤ 1 ∧
      3 * (1 / (3 * (m : ℚ) + 3)) ≤ 1 := by
  have hm : (0 : ℚ) ≤ m := Nat.cast_nonneg m
  have hpos : (0 : ℚ) < 3 * (m : ℚ) + 3 := by linarith
  refine ⟨by positivity, ?_, ?_⟩
  · rw [mul_one_div, div_le_one hpos]
    linarith
  · rw [mul_one_div, div_le_one hpos]
    linarith

/-- Inner box in the chart with the explicit radius `1/(3m + 3)`. -/
theorem chart_weakCheck_radius {m : ℕ} (Ψ : Fin m → Clause ℕ) (hd : ∀ i, Distinct (Ψ i))
    (U : Matrix (Fin (3 * m)) (Fin (3 * m)) ℚ)
    (hU : ∀ i j, |U i j| ≤ 1 / (3 * (m : ℚ) + 3)) :
    weakCheck Ψ (chart U) (chart_symmetric U) = true := by
  obtain ⟨h0, h1, h2⟩ := inner_radius m
  exact chart_weakCheck Ψ hd U _ h0 h1 h2 hU

/-- Outer box in the chart: every accepted chart point has entries in
`[-(1 + 10⁻⁵), 1 + 10⁻⁵]`. -/
theorem chart_weakCheck_bound {m : ℕ} (Ψ : Fin m → Clause ℕ)
    (U : Matrix (Fin (3 * m)) (Fin (3 * m)) ℚ)
    (hc : weakCheck Ψ (chart U) (chart_symmetric U) = true) (i j : Fin (3 * m)) :
    |chart U i j| ≤ 1 + 1 / 100000 :=
  weakCheck_offDiag_bound Ψ (chart U) (chart_symmetric U) hc i j

end PNPMission.BHPZLink.SdpRepair


