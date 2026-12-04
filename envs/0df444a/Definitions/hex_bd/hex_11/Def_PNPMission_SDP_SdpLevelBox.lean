-- Prove2me | Definitions.hex_bd.hex_11.Def_PNPMission_SDP_SdpLevelBox
-- name    : PNPMission_SDP_SdpLevelBox
-- status  : Definition
-- author  : @Frank Vega
-- created : 2026-12-03T13:22:42.305714+00:00
-- url     : https://prove2.me/theorems/bd117763-a4a3-530e-bb7a-94d5c6e7e7f9
-- title:
--   SDP solver work: Sdp Level Box
-- statement:
--   Part of the formalization toward `PNPMission.bhpz_sdp_solver` (solving the basic semidefinite relaxation of MAX NAE-3SAT): a module of definitions together with their proved supporting lemmas, uploaded unchanged from the mission's Lean code (`Theorems/Lemmas/SdpLevelBox.lean`).
--
--   Convexity of the weak feasible set and a box inside every level set below a known value.
--   * `weakFeas_convex`: the weak feasible set (`WeakFeas`, the condition accepted by `weakCheck`)
--     is convex, and the relaxed value of the canonical lift is affine along segments
--     (`sdpVal_comb`).
--   * `chart_comb`: the affine chart of `SdpAffineChart.lean` maps convex combinations to convex
--     combinations.
--   * `chart_level_box`: let `U` be a chart point accepted by the weak check with relaxed value at
--     least `t + η`, and let `0 < λ ≤ 1` with `λ·(t + η + 3m/400000) ≤ η`. Then the level test
--     `checkChartLevel Ψ t` accepts every parameter matrix `W` with
--     `|W i j - (1 - λ)·U i j| ≤ λ/(3m + 3)` for all `i, j`. So the level set at `t` contains a
--     box of half-width `λ/(3m + 3)`.
--   This file asserts nothing about an optimizer or a machine.
-- source:
--   https://github.com/frankvegadelgado/pnp/blob/p-versus-np/prove2me/mission_goal/Theorems/Lemmas/SdpLevelBox.lean; repository https://github.com/frankvegadelgado/pnp, branch p-versus-np

/-
Convexity of the weak feasible set and a box inside every level set below a known value.

* `weakFeas_convex`: the weak feasible set (`WeakFeas`, the condition accepted by `weakCheck`)
  is convex, and the relaxed value of the canonical lift is affine along segments
  (`sdpVal_comb`).
* `chart_comb`: the affine chart of `SdpAffineChart.lean` maps convex combinations to convex
  combinations.
* `chart_level_box`: let `U` be a chart point accepted by the weak check with relaxed value at
  least `t + η`, and let `0 < λ ≤ 1` with `λ·(t + η + 3m/400000) ≤ η`. Then the level test
  `checkChartLevel Ψ t` accepts every parameter matrix `W` with
  `|W i j - (1 - λ)·U i j| ≤ λ/(3m + 3)` for all `i, j`. So the level set at `t` contains a
  box of half-width `λ/(3m + 3)`.

This file asserts nothing about an optimizer or a machine.
-/
import Definitions.hex_1d.hex_9e.Def_PNPMission_SDP_SdpBalls
import Definitions.hex_a0.hex_97.Def_PNPMission_SDP_SdpOptimizationBudget

open PNP.Gadget PNP.Semantics
open PNPMission.RationalPsd

namespace PNPMission.BHPZLink.SdpRepair

/-- The condition accepted by the weak check, as a proposition. -/
def WeakFeas {m : ℕ} (Ψ : Fin m → Clause ℕ) (G : Matrix (Fin (3 * m)) (Fin (3 * m)) ℚ) :
    Prop :=
  (∀ i, G i i = 1) ∧
    (∀ i : Fin m, SlackLocal (1 / 100000)
      (G.submatrix (canonicalIndex Ψ) (canonicalIndex Ψ)) i.val (Ψ i)) ∧
    (G.map (fun q : ℚ => (q : ℝ)) +
      (1 / 100000 : ℝ) • (1 : Matrix (Fin (3 * m)) (Fin (3 * m)) ℝ)).PosSemidef

theorem weakCheck_iff_feas {m : ℕ} (Ψ : Fin m → Clause ℕ)
    (G : Matrix (Fin (3 * m)) (Fin (3 * m)) ℚ) (hs : ∀ i j, G i j = G j i) :
    weakCheck Ψ G hs = true ↔ WeakFeas Ψ G :=
  weakCheck_iff Ψ G hs

/-! ### Linearity of the correlations and of the relaxed value -/

theorem ext_comb {N n : ℕ} (G H : Matrix (Fin n) (Fin n) ℚ) (v : Fin N → Fin n) (a b : ℚ)
    (p q : ℕ) :
    PNPMission.BHPZLink.ext ((a • G + b • H).submatrix v v) p q =
      a * PNPMission.BHPZLink.ext (G.submatrix v v) p q +
        b * PNPMission.BHPZLink.ext (H.submatrix v v) p q := by
  unfold PNPMission.BHPZLink.ext
  split_ifs <;> simp

theorem occCorr_comb {N n : ℕ} (G H : Matrix (Fin n) (Fin n) ℚ) (v : Fin N → Fin n)
    (a b : ℚ) (p : ℕ) (s : Bool) (q : ℕ) (t : Bool) :
    occCorr ((a • G + b • H).submatrix v v) p s q t =
      a * occCorr (G.submatrix v v) p s q t + b * occCorr (H.submatrix v v) p s q t := by
  unfold occCorr
  rw [ext_comb]
  ring

theorem corr_comb {N n : ℕ} (G H : Matrix (Fin n) (Fin n) ℚ) (v : Fin N → Fin n)
    (a b : ℚ) (i : ℕ) (c : Clause ℕ) :
    corrA ((a • G + b • H).submatrix v v) i c =
        a * corrA (G.submatrix v v) i c + b * corrA (H.submatrix v v) i c ∧
      corrB ((a • G + b • H).submatrix v v) i c =
        a * corrB (G.submatrix v v) i c + b * corrB (H.submatrix v v) i c ∧
      corrD ((a • G + b • H).submatrix v v) i c =
        a * corrD (G.submatrix v v) i c + b * corrD (H.submatrix v v) i c := by
  unfold corrA corrB corrD
  exact ⟨occCorr_comb G H v a b _ _ _ _, occCorr_comb G H v a b _ _ _ _,
    occCorr_comb G H v a b _ _ _ _⟩

theorem clauseSdp_comb {N n : ℕ} (G H : Matrix (Fin n) (Fin n) ℚ) (v : Fin N → Fin n)
    (a b : ℚ) (hab : a + b = 1) (i : ℕ) (c : Clause ℕ) :
    clauseSdp ((a • G + b • H).submatrix v v) i c =
      a * clauseSdp (G.submatrix v v) i c + b * clauseSdp (H.submatrix v v) i c := by
  obtain ⟨hA, hB, hD⟩ := corr_comb G H v a b i c
  unfold clauseSdp
  rw [hA, hB, hD]
  linear_combination (-3 / 4 : ℚ) * hab

theorem sdpVal_comb {m N n : ℕ} (Ψ : Fin m → Clause ℕ) (G H : Matrix (Fin n) (Fin n) ℚ)
    (v : Fin N → Fin n) (a b : ℚ) (hab : a + b = 1) :
    sdpVal ((a • G + b • H).submatrix v v) Ψ =
      a * sdpVal (G.submatrix v v) Ψ + b * sdpVal (H.submatrix v v) Ψ := by
  unfold sdpVal
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun i _ => clauseSdp_comb G H v a b hab i.val (Ψ i))

/-! ### Convexity -/

private theorem comb_lower (c S T a b : ℚ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (hS : c ≤ S) (hT : c ≤ T) : c ≤ a * S + b * T := by
  have h1 := mul_le_mul_of_nonneg_left hS ha
  have h2 := mul_le_mul_of_nonneg_left hT hb
  have hc : c = a * c + b * c := by rw [← add_mul, hab, one_mul]
  linarith

theorem weakFeas_convex {m : ℕ} (Ψ : Fin m → Clause ℕ)
    (G H : Matrix (Fin (3 * m)) (Fin (3 * m)) ℚ) (hG : WeakFeas Ψ G) (hH : WeakFeas Ψ H)
    (a b : ℚ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    WeakFeas Ψ (a • G + b • H) := by
  obtain ⟨gd, gl, gp⟩ := hG
  obtain ⟨hd, hl, hp⟩ := hH
  refine ⟨?_, ?_, ?_⟩
  · intro p
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    rw [gd p, hd p]
    linarith
  · intro i
    obtain ⟨hA, hB, hD⟩ := corr_comb G H (canonicalIndex Ψ) a b i.val (Ψ i)
    obtain ⟨g0, g1, g2, g3⟩ := gl i
    obtain ⟨h0, h1, h2, h3⟩ := hl i
    unfold SlackLocal
    rw [hA, hB, hD]
    refine ⟨?_, ?_, ?_, ?_⟩
    · have := comb_lower _ _ _ a b ha hb hab g0 h0
      linarith
    · have := comb_lower _ _ _ a b ha hb hab g1 h1
      linarith
    · have := comb_lower _ _ _ a b ha hb hab g2 h2
      linarith
    · have := comb_lower _ _ _ a b ha hb hab g3 h3
      linarith
  · have habR : (a : ℝ) + (b : ℝ) = 1 := by exact_mod_cast hab
    have e : (a • G + b • H).map (fun q : ℚ => (q : ℝ)) +
        (1 / 100000 : ℝ) • (1 : Matrix (Fin (3 * m)) (Fin (3 * m)) ℝ) =
        (a : ℝ) • (G.map (fun q : ℚ => (q : ℝ)) +
          (1 / 100000 : ℝ) • (1 : Matrix (Fin (3 * m)) (Fin (3 * m)) ℝ)) +
        (b : ℝ) • (H.map (fun q : ℚ => (q : ℝ)) +
          (1 / 100000 : ℝ) • (1 : Matrix (Fin (3 * m)) (Fin (3 * m)) ℝ)) := by
      ext i j
      simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply, Matrix.one_apply,
        smul_eq_mul, Rat.cast_add, Rat.cast_mul]
      split_ifs
      · linear_combination (-(1 / 100000 : ℝ)) * habR
      · ring
    rw [e]
    exact (gp.smul (by exact_mod_cast ha)).add (hp.smul (by exact_mod_cast hb))

/-! ### The chart along segments -/

theorem chart_comb {n : ℕ} (U V : Matrix (Fin n) (Fin n) ℚ) (a b : ℚ) (hab : a + b = 1) :
    chart (a • U + b • V) = a • chart U + b • chart V := by
  ext i j
  by_cases h : i = j
  · simp only [chart, if_pos h, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    linarith
  · simp only [chart, if_neg h, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    ring

/-! ### A box in every level set below a known value -/

/-- If the chart point `U` is weakly feasible with relaxed value at least `t + η`, the level test
at `t` accepts the whole box of half-width `λ/(3m + 3)` around `(1 - λ)·U`, whenever
`0 < λ ≤ 1` and `λ·(t + η + 3m/400000) ≤ η`. -/
theorem chart_level_box {m : ℕ} (Ψ : Fin m → Clause ℕ) (hd : ∀ i, Distinct (Ψ i))
    (U : Matrix (Fin (3 * m)) (Fin (3 * m)) ℚ) (t η lam : ℚ)
    (hU : weakCheck Ψ (chart U) (chart_symmetric U) = true)
    (hval : t + η ≤ sdpVal ((chart U).submatrix (canonicalIndex Ψ) (canonicalIndex Ψ)) Ψ)
    (hl0 : 0 < lam) (hl1 : lam ≤ 1) (hη : lam * (t + η + 3 / 400000 * (m : ℚ)) ≤ η)
    (W : Matrix (Fin (3 * m)) (Fin (3 * m)) ℚ)
    (hW : ∀ i j, |W i j - (1 - lam) * U i j| ≤ lam / (3 * (m : ℚ) + 3)) :
    checkChartLevel Ψ t W = true := by
  have hne : lam ≠ 0 := hl0.ne'
  set V : Matrix (Fin (3 * m)) (Fin (3 * m)) ℚ := lam⁻¹ • (W - (1 - lam) • U) with hVdef
  have hV : ∀ i j, |V i j| ≤ 1 / (3 * (m : ℚ) + 3) := by
    intro i j
    have e : V i j = lam⁻¹ * (W i j - (1 - lam) * U i j) := by
      simp only [hVdef, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
    rw [e, abs_mul, abs_of_pos (inv_pos.mpr hl0)]
    calc lam⁻¹ * |W i j - (1 - lam) * U i j| ≤ lam⁻¹ * (lam / (3 * (m : ℚ) + 3)) :=
          mul_le_mul_of_nonneg_left (hW i j) (inv_nonneg.mpr hl0.le)
      _ = 1 / (3 * (m : ℚ) + 3) := by rw [← mul_div_assoc, inv_mul_cancel₀ hne]
  have hVc := chart_weakCheck_radius Ψ hd V hV
  have hWeq : W = (1 - lam) • U + lam • V := by
    ext i j
    simp only [hVdef, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
    rw [← mul_assoc, mul_inv_cancel₀ hne, one_mul]
    ring
  have hab : (1 - lam) + lam = 1 := by ring
  have hchart : chart W = (1 - lam) • chart U + lam • chart V := by
    rw [hWeq]
    exact chart_comb U V (1 - lam) lam hab
  have fU := (weakCheck_iff_feas Ψ _ _).mp hU
  have fV := (weakCheck_iff_feas Ψ _ _).mp hVc
  rw [checkChartLevel_iff]
  constructor
  · apply (weakCheck_iff_feas Ψ _ _).mpr
    rw [hchart]
    exact weakFeas_convex Ψ _ _ fU fV (1 - lam) lam (by linarith) hl0.le hab
  · rw [hchart, sdpVal_comb Ψ _ _ _ (1 - lam) lam hab]
    have hvV := (slack_objective_bounds (1 / 100000)
      ((chart V).submatrix (canonicalIndex Ψ) (canonicalIndex Ψ)) Ψ fV.2.1).1
    have h1 := mul_le_mul_of_nonneg_left hval (by linarith : (0 : ℚ) ≤ 1 - lam)
    have h2 := mul_le_mul_of_nonneg_left hvV hl0.le
    nlinarith

end PNPMission.BHPZLink.SdpRepair


