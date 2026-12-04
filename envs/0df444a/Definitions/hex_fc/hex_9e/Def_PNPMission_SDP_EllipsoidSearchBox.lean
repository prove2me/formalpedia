-- Prove2me | Definitions.hex_fc.hex_9e.Def_PNPMission_SDP_EllipsoidSearchBox
-- name    : PNPMission_SDP_EllipsoidSearchBox
-- status  : Definition
-- author  : @Frank Vega
-- created : 2026-12-03T13:26:40.188656+00:00
-- url     : https://prove2.me/theorems/fc9e57a2-2ae1-51e4-b8a6-37ec998d9baa
-- title:
--   SDP solver work: Ellipsoid Search Box
-- statement:
--   Part of the formalization toward `PNPMission.bhpz_sdp_solver` (solving the basic semidefinite relaxation of MAX NAE-3SAT): a module of definitions together with their proved supporting lemmas, uploaded unchanged from the mission's Lean code (`Theorems/Lemmas/EllipsoidSearchBox.lean`).
--
--   Completeness of the actual rational search when a positive-radius level box exists.
-- source:
--   https://github.com/frankvegadelgado/pnp/blob/p-versus-np/prove2me/mission_goal/Theorems/Lemmas/EllipsoidSearchBox.lean; repository https://github.com/frankvegadelgado/pnp, branch p-versus-np

/- Completeness of the actual rational search when a positive-radius level box exists. -/
import Definitions.hex_8a.hex_be.Def_PNPMission_SDP_EllipsoidSearchVolume

open Matrix MeasureTheory PNP.Gadget PNP.Semantics PNPMission.RationalPsd
open PNPMission.Ellipsoid

namespace PNPMission.BHPZLink.SdpRepair

theorem initial_center_cast (k : ℕ) (R : ℚ) :
    castVector (initialEllipsoid k R).center = 0 := by
  ext i
  simp [initialEllipsoid, castVector]

theorem initial_factor_cast (k : ℕ) (R : ℚ) :
    castMatrix (initialEllipsoid k R).factor = (R : ℝ) • (1 : Matrix (Fin k) (Fin k) ℝ) := by
  ext i j
  by_cases h : i=j <;> simp [initialEllipsoid, castMatrix, h]

/-- Failure on a body containing a box is bounded by 4(k+1)k log(R/rho),
for the actual rational search started at radius R. -/
theorem levelSearch_failure_box {m : ℕ} (Ψ : Fin m → Clause ℕ) (t : ℚ)
    (hk : 2 ≤ 3*m*(3*m)) (b : Fin (3*m*(3*m)) → ℝ) (rho M : ℝ) (R : ℚ)
    (hrho : 0 < rho) (hR : 0 < (R : ℝ))
    (hM : ∀ i, |b i| + rho ≤ M) (hRM : ((3*m*(3*m) : ℕ) : ℝ) * M^2 ≤ (R : ℝ)^2)
    (hw : ∃ V, checkChartLevel Ψ t V = true)
    (hcuts : ∀ H, ValidLevelCut Ψ t H → ∀ x ∈ Metric.closedBall b rho,
      0 ≤ castVector (flat H.coeff) ⬝ᵥ x + (H.bias : ℝ))
    (fuel : ℕ) (hfail : levelSearch Ψ t fuel (initialEllipsoid (3*m*(3*m)) R) = none) :
    (fuel : ℝ) ≤ 4 * (((3*m*(3*m) : ℕ) : ℝ)+1) *
      (((3*m*(3*m) : ℕ) : ℝ) * Real.log ((R : ℝ)/rho)) := by
  let k := 3*m*(3*m)
  let s := initialEllipsoid k R
  have hc : castVector s.center = 0 := initial_center_cast k R
  have hL : castMatrix s.factor = (R : ℝ) • (1 : Matrix (Fin k) (Fin k) ℝ) := initial_factor_cast k R
  have hdet : (castMatrix s.factor).det ≠ 0 := by
    rw [hL, Matrix.det_smul, Matrix.det_one, Fintype.card_fin, mul_one]
    exact pow_ne_zero _ hR.ne'
  have hK : Metric.closedBall b rho ⊆ ell (castVector s.center) (castMatrix s.factor) := by
    rw [hc, hL]
    exact box_subset_ell b rho R M hrho.le hR hM hRM
  have hpow : 0 < (2*rho)^k := pow_pos (by positivity) k
  have hVK : volume (Metric.closedBall b rho) = ENNReal.ofReal ((2*rho)^k) := by
    rw [Real.volume_pi_closedBall b hrho.le, Fintype.card_fin]
  have hV0 : volume (Metric.closedBall b rho) ≠ 0 := by
    rw [hVK]
    exact (ENNReal.ofReal_pos.mpr hpow).ne'
  have hE : volume (ell (castVector s.center) (castMatrix s.factor)) ≤
      ENNReal.ofReal ((R : ℝ)^k * 2^k) := by
    rw [hc, hL]
    exact volume_scaled_ell_le R hR.le
  have hWtop := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hE
  have hit := levelSearch_failure_steps Ψ t hk _ hw hcuts fuel s hdet hK hV0 hfail
  have hVr : (volume (Metric.closedBall b rho)).toReal = (2*rho)^k := by
    rw [hVK, ENNReal.toReal_ofReal hpow.le]
  have hWle : (volume (ell (castVector s.center) (castMatrix s.factor))).toReal ≤
      (R : ℝ)^k * 2^k := by
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hE
    rwa [ENNReal.toReal_ofReal (by positivity)] at h
  have hVW : (2*rho)^k ≤ (volume (ell (castVector s.center) (castMatrix s.factor))).toReal := by
    rw [← hVr]
    exact ENNReal.toReal_mono hWtop (measure_mono hK)
  have hlog : Real.log ((volume (ell (castVector s.center) (castMatrix s.factor))).toReal /
      (volume (Metric.closedBall b rho)).toReal) ≤ (k : ℝ) * Real.log ((R : ℝ)/rho) := by
    rw [hVr]
    have hratio : (R : ℝ)^k * 2^k / (2*rho)^k = ((R : ℝ)/rho)^k := by
      rw [mul_pow (2 : ℝ) rho k, div_pow, mul_comm ((R : ℝ)^k) (2^k),
        mul_div_mul_left _ _ (pow_ne_zero k two_ne_zero)]
    have hle := div_le_div_of_nonneg_right hWle hpow.le
    rw [hratio] at hle
    calc Real.log ((volume (ell (castVector s.center) (castMatrix s.factor))).toReal / (2*rho)^k)
        ≤ Real.log (((R : ℝ)/rho)^k) :=
          Real.log_le_log (div_pos (lt_of_lt_of_le hpow hVW) hpow) hle
      _ = (k : ℝ) * Real.log ((R : ℝ)/rho) := Real.log_pow _ _
  exact hit.trans (mul_le_mul_of_nonneg_left hlog (by positivity))

/-- A genuine higher-level witness creates a box kept by every cut. With
more fuel than the proven box bound, the actual search returns a witness. -/
theorem levelSearch_complete_box {m : ℕ} (Ψ : Fin m → Clause ℕ)
    (hd : ∀ i, Distinct (Ψ i)) (hk : 2 ≤ 3*m*(3*m))
    (U : Matrix (Fin (3*m)) (Fin (3*m)) ℚ) (t eta lam : ℚ)
    (hU : weakCheck Ψ (chart U) (chart_symmetric U) = true)
    (hval : t+eta ≤ sdpVal ((chart U).submatrix (canonicalIndex Ψ) (canonicalIndex Ψ)) Ψ)
    (heta : 0 ≤ eta) (hl0 : 0 < lam) (hl1 : lam ≤ 1)
    (hbudget : lam * (t+eta+3/400000*(m:ℚ)) ≤ eta)
    (R : ℚ) (M : ℝ) (hR : 0 < (R : ℝ))
    (hM : ∀ i, |(((1-lam)*flat U i : ℚ) : ℝ)| + ((lam/(3*(m:ℚ)+3) : ℚ) : ℝ) ≤ M)
    (hRM : ((3*m*(3*m) : ℕ) : ℝ)*M^2 ≤ (R : ℝ)^2)
    (fuel : ℕ)
    (hfuel : 4 * (((3*m*(3*m) : ℕ) : ℝ)+1) *
      (((3*m*(3*m) : ℕ) : ℝ)*Real.log ((R:ℝ)/((lam/(3*(m:ℚ)+3) : ℚ) : ℝ))) < fuel) :
    ∃ V, levelSearch Ψ t fuel (initialEllipsoid (3*m*(3*m)) R) = some V := by
  have hrho : (0 : ℝ) < ((lam/(3*(m:ℚ)+3) : ℚ) : ℝ) := by
    exact_mod_cast (div_pos hl0 (by positivity : (0:ℚ)<3*(m:ℚ)+3))
  have hw : ∃ V, checkChartLevel Ψ t V = true :=
    ⟨U, (checkChartLevel_iff Ψ t U).mpr ⟨hU, by linarith⟩⟩
  have hcuts : ∀ H, ValidLevelCut Ψ t H →
      ∀ x ∈ Metric.closedBall (fun i => (((1-lam)*flat U i : ℚ):ℝ))
        ((lam/(3*(m:ℚ)+3) : ℚ):ℝ),
      0 ≤ castVector (flat H.coeff) ⬝ᵥ x + (H.bias:ℝ) := by
    intro H hin x hx
    exact level_cut_box Ψ hd U t eta lam hU hval hl0 hl1 hbudget H hin x hx
  cases he : levelSearch Ψ t fuel (initialEllipsoid (3*m*(3*m)) R) with
  | some V => exact ⟨V, rfl⟩
  | none =>
    have hb := levelSearch_failure_box Ψ t hk _ _ M R hrho hR hM hRM hw hcuts fuel he
    exact False.elim ((not_lt_of_ge hb) hfuel)

end PNPMission.BHPZLink.SdpRepair


