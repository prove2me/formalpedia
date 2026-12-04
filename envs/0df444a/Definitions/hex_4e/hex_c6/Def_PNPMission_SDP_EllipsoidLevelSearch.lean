-- Prove2me | Definitions.hex_4e.hex_c6.Def_PNPMission_SDP_EllipsoidLevelSearch
-- name    : PNPMission_SDP_EllipsoidLevelSearch
-- status  : Definition
-- author  : @Frank Vega
-- created : 2026-12-03T13:24:59.699981+00:00
-- url     : https://prove2.me/theorems/4ec6a111-d937-5b49-88a5-56cfeb49d36b
-- title:
--   SDP solver work: Ellipsoid Level Search
-- statement:
--   Part of the formalization toward `PNPMission.bhpz_sdp_solver` (solving the basic semidefinite relaxation of MAX NAE-3SAT): a module of definitions together with their proved supporting lemmas, uploaded unchanged from the mission's Lean code (`Theorems/Lemmas/EllipsoidLevelSearch.lean`).
--
--   A finite, executable rational ellipsoid search using the mission's actual
--   separation oracle. Every returned parameter matrix passes the mission level
--   test. The fuel bound is supplied by the caller: this file does NOT prove
--   that a particular polynomial fuel suffices, bounded entry growth, or TM2
--   runtime. In particular, `none` is not claimed to certify infeasibility.
-- source:
--   https://github.com/frankvegadelgado/pnp/blob/p-versus-np/prove2me/mission_goal/Theorems/Lemmas/EllipsoidLevelSearch.lean; repository https://github.com/frankvegadelgado/pnp, branch p-versus-np

/-
A finite, executable rational ellipsoid search using the mission's actual
separation oracle. Every returned parameter matrix passes the mission level
test. The fuel bound is supplied by the caller: this file does NOT prove
that a particular polynomial fuel suffices, bounded entry growth, or TM2
runtime. In particular, `none` is not claimed to certify infeasibility.
-/
import Definitions.hex_6c.hex_79.Def_PNPMission_SDP_RationalEllipsoidIteration
import Definitions.hex_6f.hex_60.Def_PNPMission_SDP_EllipsoidSdp

open Matrix PNP.Gadget PNP.Semantics PNPMission.RationalPsd
open PNPMission.Ellipsoid

namespace PNPMission.BHPZLink.SdpRepair

/-- Rational centre and linear factor of the current ellipsoid. -/
structure RationalEllipsoidState (k : ℕ) where
  center : Fin k → ℚ
  factor : Matrix (Fin k) (Fin k) ℚ

/-- Start with the ball of radius R in the Euclidean norm. -/
def initialEllipsoid (k : ℕ) (R : ℚ) : RationalEllipsoidState k :=
  ⟨0, R • (1 : Matrix (Fin k) (Fin k) ℚ)⟩

/-- The flattened, negated coefficient vector points toward the discarded half-space. -/
def levelDirection {m : ℕ} (H : AffineCut (3*m)) : Fin (3*m*(3*m)) → ℚ :=
  fun i => -flat H.coeff i

def advanceEllipsoid {k : ℕ} (s : RationalEllipsoidState k) (a : Fin k → ℚ) :
    RationalEllipsoidState k :=
  ⟨rationalNextCenter s.center a s.factor, rationalNextMatrix a s.factor⟩

/-- Finite rational search. A rejection leads to a concrete rational central-cut
update; it is never treated as a global infeasibility certificate. -/
def levelSearch {m : ℕ} (Ψ : Fin m → Clause ℕ) (t : ℚ) :
    ℕ → RationalEllipsoidState (3*m*(3*m)) →
      Option (Matrix (Fin (3*m)) (Fin (3*m)) ℚ)
  | 0, _ => none
  | fuel+1, s =>
    match separateChart (1/100000) (levelCuts Ψ (1/100000) t) (unflat s.center) with
    | .accepted _ => some (unflat s.center)
    | .separated H _ _ =>
      let a := levelDirection H
      if a ᵥ* s.factor = 0 then none
      else levelSearch Ψ t fuel (advanceEllipsoid s a)

/-- Every accepted output really passes the exact rational level check. -/
theorem levelSearch_sound {m : ℕ} (Ψ : Fin m → Clause ℕ) (t : ℚ) (fuel : ℕ)
    (s : RationalEllipsoidState (3*m*(3*m)))
    (U : Matrix (Fin (3*m)) (Fin (3*m)) ℚ) (h : levelSearch Ψ t fuel s = some U) :
    checkChartLevel Ψ t U = true := by
  induction fuel generalizing s with
  | zero => simp [levelSearch] at h
  | succ fuel ih =>
    simp only [levelSearch] at h
    cases ho : separateChart (1/100000) (levelCuts Ψ (1/100000) t) (unflat s.center) with
    | accepted hv =>
      rw [ho] at h
      have heq : unflat s.center = U := Option.some.inj h
      subst U
      exact (checkChart_iff _ _ _).mpr hv
    | separated H hn hi =>
      rw [ho] at h
      dsimp only at h
      split_ifs at h
      exact ih _ h

/-- Soundness in the original SDP formulation, rather than merely the Boolean oracle API. -/
theorem levelSearch_output {m : ℕ} (Ψ : Fin m → Clause ℕ) (t : ℚ) (fuel : ℕ)
    (s : RationalEllipsoidState (3*m*(3*m)))
    (U : Matrix (Fin (3*m)) (Fin (3*m)) ℚ) (h : levelSearch Ψ t fuel s = some U) :
    weakCheck Ψ (chart U) (chart_symmetric U) = true ∧
      t ≤ sdpVal ((chart U).submatrix (canonicalIndex Ψ) (canonicalIndex Ψ)) Ψ :=
  (checkChartLevel_iff Ψ t U).mp (levelSearch_sound Ψ t fuel s U h)


@[simp] theorem unflat_flat {n : ℕ} (U : Matrix (Fin n) (Fin n) ℚ) : unflat (flat U) = U := by
  ext i j
  simp [unflat, flat]

/-- The actual oracle coefficient orientation keeps every accepted level point
that was in the current ellipsoid. -/
theorem levelCut_keeps {m : ℕ} (s : RationalEllipsoidState (3*m*(3*m)))
    (H : AffineCut (3*m)) (hout : H.eval (unflat s.center) < 0)
    (V : Matrix (Fin (3*m)) (Fin (3*m)) ℚ) (hin : 0 ≤ H.eval V)
    (hk : 2 ≤ 3*m*(3*m)) (hg : levelDirection H ᵥ* s.factor ≠ 0)
    (hV : castVector (flat V) ∈ ell (castVector s.center) (castMatrix s.factor)) :
    castVector (flat V) ∈
      ell (castVector (advanceEllipsoid s (levelDirection H)).center)
        (castMatrix (advanceEllipsoid s (levelDirection H)).factor) := by
  have hout' : flat H.coeff ⬝ᵥ s.center + H.bias < 0 := by
    change (∑ k, flat H.coeff k * s.center k) + H.bias < 0
    rw [← eval_unflat]
    exact hout
  have hin' : 0 ≤ flat H.coeff ⬝ᵥ flat V + H.bias := by
    change 0 ≤ (∑ k, flat H.coeff k * flat V k) + H.bias
    rw [← eval_unflat, unflat_flat]
    exact hin
  have hcutQ : levelDirection H ⬝ᵥ (flat V - s.center) ≤ 0 := by
    change (-flat H.coeff) ⬝ᵥ (flat V - s.center) ≤ 0
    rw [neg_dotProduct, dotProduct_sub]
    linarith
  have hcast : ((levelDirection H ⬝ᵥ (flat V-s.center) : ℚ) : ℝ) =
      castVector (levelDirection H) ⬝ᵥ (castVector (flat V) - castVector s.center) := by
    simp [castVector, dotProduct]
  have hcutR : castVector (levelDirection H) ⬝ᵥ
      (castVector (flat V) - castVector s.center) ≤ 0 := by
    rw [← hcast]
    exact_mod_cast hcutQ
  exact rationalNext_contains hk s.center (levelDirection H) s.factor hg ⟨hV, hcutR⟩

end PNPMission.BHPZLink.SdpRepair


