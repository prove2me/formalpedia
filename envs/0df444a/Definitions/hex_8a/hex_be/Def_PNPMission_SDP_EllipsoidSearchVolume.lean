-- Prove2me | Definitions.hex_8a.hex_be.Def_PNPMission_SDP_EllipsoidSearchVolume
-- name    : PNPMission_SDP_EllipsoidSearchVolume
-- status  : Definition
-- author  : @Frank Vega
-- created : 2026-12-03T13:26:01.621148+00:00
-- url     : https://prove2.me/theorems/8abeba43-ca31-503c-84c0-67292004577f
-- title:
--   SDP solver work: Ellipsoid Search Volume
-- statement:
--   Part of the formalization toward `PNPMission.bhpz_sdp_solver` (solving the basic semidefinite relaxation of MAX NAE-3SAT): a module of definitions together with their proved supporting lemmas, uploaded unchanged from the mission's Lean code (`Theorems/Lemmas/EllipsoidSearchVolume.lean`).
--
--   A quantitative failure certificate for the actual finite rational level search.
--   The search is not replaced by a global decision oracle. Every rejected step
--   preserves a supplied target body and shrinks its containing ellipsoid.
-- source:
--   https://github.com/frankvegadelgado/pnp/blob/p-versus-np/prove2me/mission_goal/Theorems/Lemmas/EllipsoidSearchVolume.lean; repository https://github.com/frankvegadelgado/pnp, branch p-versus-np

/-
A quantitative failure certificate for the actual finite rational level search.
The search is not replaced by a global decision oracle. Every rejected step
preserves a supplied target body and shrinks its containing ellipsoid.
-/
import Definitions.hex_4e.hex_c6.Def_PNPMission_SDP_EllipsoidLevelSearch

open Matrix MeasureTheory PNP.Gadget PNP.Semantics PNPMission.RationalPsd
open PNPMission.Ellipsoid

namespace PNPMission.BHPZLink.SdpRepair

def ValidLevelCut {m : ℕ} (Ψ : Fin m → Clause ℕ) (t : ℚ) (H : AffineCut (3*m)) : Prop :=
  ∀ V, checkChartLevel Ψ t V = true → 0 ≤ H.eval V

/-- A cut that excludes the query and keeps a level witness has nonzero normal. -/
theorem levelDirection_ne_zero {m : ℕ} (Ψ : Fin m → Clause ℕ) (t : ℚ)
    (H : AffineCut (3*m)) (c : Fin (3*m*(3*m)) → ℚ)
    (hout : H.eval (unflat c) < 0) (hin : ValidLevelCut Ψ t H)
    (hw : ∃ V, checkChartLevel Ψ t V = true) : levelDirection H ≠ 0 := by
  intro hz
  have hc : flat H.coeff = 0 := by
    funext i
    have hi : -flat H.coeff i = 0 := congrFun hz i
    simpa using hi
  have hout' : H.bias < 0 := by
    rw [eval_unflat, hc] at hout
    simpa using hout
  obtain ⟨V, hV⟩ := hw
  have hv := hin V hV
  have he : H.eval V = H.bias := by
    rw [← unflat_flat V, eval_unflat, hc]
    simp
  rw [he] at hv
  linarith

/-- An invertible rational factor cannot turn a nonzero normal into zero. -/
theorem transformedDirection_ne_zero {k : ℕ} (a : Fin k → ℚ)
    (L : Matrix (Fin k) (Fin k) ℚ) (ha : a ≠ 0) (hL : (castMatrix L).det ≠ 0) :
    a ᵥ* L ≠ 0 := by
  have haR : castVector a ≠ 0 := by
    intro h
    apply ha
    funext i
    have hi : (a i : ℝ) = 0 := congrFun h i
    have : a i = 0 := by exact_mod_cast hi
    exact this
  have h := vecMul_ne_zero_of_det (castVector a) (castMatrix L) hL haR
  intro hz
  apply h
  rw [← castVector_vecMul, hz]
  ext i
  simp [castVector]

/-- Exponential decay rate of the implemented rational step. -/
noncomputable def searchRate (k : ℕ) : ENNReal :=
  ENNReal.ofReal (Real.exp (-1 / (4 * ((k : ℝ) + 1))))

/-- Actual search failure, not an oracle premise, implies volume decay for
any target body kept by all valid separating cuts. -/
theorem levelSearch_failure_volume {m : ℕ} (Ψ : Fin m → Clause ℕ) (t : ℚ)
    (hk : 2 ≤ 3*m*(3*m)) (K : Set (Fin (3*m*(3*m)) → ℝ))
    (hw : ∃ V, checkChartLevel Ψ t V = true)
    (hcuts : ∀ H, ValidLevelCut Ψ t H → ∀ x ∈ K,
      0 ≤ castVector (flat H.coeff) ⬝ᵥ x + (H.bias : ℝ))
    (fuel : ℕ) (s : RationalEllipsoidState (3*m*(3*m)))
    (hL : (castMatrix s.factor).det ≠ 0)
    (hK : K ⊆ ell (castVector s.center) (castMatrix s.factor))
    (hfail : levelSearch Ψ t fuel s = none) :
    volume K ≤ searchRate (3*m*(3*m)) ^ fuel *
      volume (ell (castVector s.center) (castMatrix s.factor)) := by
  induction fuel generalizing s with
  | zero => simpa using measure_mono hK
  | succ fuel ih =>
    cases ho : separateChart (1/100000) (levelCuts Ψ (1/100000) t) (unflat s.center) with
    | accepted hv => simp [levelSearch, ho] at hfail
    | separated H hout hin =>
      have hv : ValidLevelCut Ψ t H := by
        intro V hV
        exact hin V ((checkChart_iff _ _ _).mp hV)
      have ha := levelDirection_ne_zero Ψ t H s.center hout hv hw
      have hg := transformedDirection_ne_zero (levelDirection H) s.factor ha hL
      have hnext : levelSearch Ψ t fuel (advanceEllipsoid s (levelDirection H)) = none := by
        simpa [levelSearch, ho, hg] using hfail
      have hhalf : ∀ x ∈ K,
          castVector (levelDirection H) ⬝ᵥ (x - castVector s.center) ≤ 0 := by
        intro x hx
        have hcQ : (∑ i, flat H.coeff i * s.center i) + H.bias ≤ 0 := by
          rw [← eval_unflat]
          exact hout.le
        have hc : castVector (flat H.coeff) ⬝ᵥ castVector s.center + (H.bias : ℝ) ≤ 0 := by
          change (∑ i, ((flat H.coeff i : ℚ) : ℝ) * (s.center i : ℝ)) + (H.bias : ℝ) ≤ 0
          exact_mod_cast hcQ
        have hh := halfspace_of_cut (castVector (flat H.coeff)) (castVector s.center) x
          (H.bias : ℝ) hc (hcuts H hv x hx)
        have he : castVector (levelDirection H) = -castVector (flat H.coeff) := by
          ext i
          simp [castVector, levelDirection]
        rw [he]
        exact hh
      have hKn : K ⊆ ell (castVector (advanceEllipsoid s (levelDirection H)).center)
          (castMatrix (advanceEllipsoid s (levelDirection H)).factor) := by
        intro x hx
        exact rationalNext_contains hk s.center (levelDirection H) s.factor hg ⟨hK hx, hhalf x hx⟩
      have hLn : (castMatrix (advanceEllipsoid s (levelDirection H)).factor).det ≠ 0 :=
        rationalNext_det_ne_zero hk _ _ hg hL
      have hrec := ih (advanceEllipsoid s (levelDirection H)) hLn hKn hnext
      have hvol := rationalNext_volume hk s.center (levelDirection H) s.factor hg
      change volume K ≤ searchRate _ ^ (fuel+1) * _
      calc volume K ≤ _ := hrec
        _ ≤ searchRate (3*m*(3*m)) ^ fuel *
              (searchRate (3*m*(3*m)) * volume (ell (castVector s.center) (castMatrix s.factor))) :=
            mul_le_mul_of_nonneg_left hvol zero_le
        _ = _ := by ring

/-- Real logarithmic bound for the actual rational transition's decay rate. -/
theorem search_steps_bound (k fuel : ℕ) (V W : ℝ) (hV : 0 < V)
    (h : V ≤ Real.exp ((fuel : ℝ) * (-1 / (4 * ((k : ℝ) + 1)))) * W) :
    (fuel : ℝ) ≤ 4 * ((k : ℝ) + 1) * Real.log (W / V) := by
  have hE := Real.exp_pos ((fuel : ℝ) * (-1 / (4 * ((k : ℝ) + 1))))
  have hW : 0 < W := by
    by_contra hw
    have hw' : W ≤ 0 := le_of_not_gt hw
    have := mul_le_mul_of_nonneg_left hw' hE.le
    linarith
  have hk : (0 : ℝ) < 4 * ((k : ℝ) + 1) := by positivity
  have h1 : V / W ≤ Real.exp ((fuel : ℝ) * (-1 / (4 * ((k : ℝ) + 1)))) :=
    (div_le_iff₀ hW).mpr h
  have h2 := Real.log_le_log (div_pos hV hW) h1
  rw [Real.log_exp, Real.log_div hV.ne' hW.ne'] at h2
  rw [Real.log_div hW.ne' hV.ne']
  have h3 : (fuel : ℝ) * (-1 / (4 * ((k : ℝ) + 1))) * (4 * ((k : ℝ) + 1)) = -(fuel : ℝ) := by
    rw [mul_assoc, div_mul_cancel₀ (-1 : ℝ) hk.ne']
    ring
  have h4 := mul_le_mul_of_nonneg_right h2 hk.le
  rw [h3] at h4
  nlinarith

/-- Failure cannot persist beyond the volume-ratio bound when a positive-volume
body is retained. The same executable search is used in the conclusion. -/
theorem levelSearch_failure_steps {m : ℕ} (Ψ : Fin m → Clause ℕ) (t : ℚ)
    (hk : 2 ≤ 3*m*(3*m)) (K : Set (Fin (3*m*(3*m)) → ℝ))
    (hw : ∃ V, checkChartLevel Ψ t V = true)
    (hcuts : ∀ H, ValidLevelCut Ψ t H → ∀ x ∈ K,
      0 ≤ castVector (flat H.coeff) ⬝ᵥ x + (H.bias : ℝ))
    (fuel : ℕ) (s : RationalEllipsoidState (3*m*(3*m)))
    (hL : (castMatrix s.factor).det ≠ 0)
    (hK : K ⊆ ell (castVector s.center) (castMatrix s.factor))
    (hV : volume K ≠ 0) (hfail : levelSearch Ψ t fuel s = none) :
    (fuel : ℝ) ≤ 4 * ((3*m*(3*m) : ℕ) + 1) *
      Real.log ((volume (ell (castVector s.center) (castMatrix s.factor))).toReal / (volume K).toReal) := by
  have hWtop : volume (ell (castVector s.center) (castMatrix s.factor)) ≠ ⊤ := by
    rw [volume_ell]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (volume_unitBall_le _))
  have hVtop : volume K ≠ ⊤ := ne_top_of_le_ne_top hWtop (measure_mono hK)
  have hb := levelSearch_failure_volume Ψ t hk K hw hcuts fuel s hL hK hfail
  dsimp [searchRate] at hb
  rw [ofReal_exp_pow] at hb
  have htop : ENNReal.ofReal (Real.exp ((fuel : ℝ) *
      (-1 / (4 * (((3*m*(3*m) : ℕ) : ℝ) + 1))))) *
      volume (ell (castVector s.center) (castMatrix s.factor)) ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top hWtop
  have hr := ENNReal.toReal_mono htop hb
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le] at hr
  exact search_steps_bound _ fuel _ _ (ENNReal.toReal_pos hV hVtop) hr

end PNPMission.BHPZLink.SdpRepair


