-- Prove2me | Definitions.hex_c7.hex_72.Def_PNPMission_SDP_SdpZwickBridge
-- name    : PNPMission_SDP_SdpZwickBridge
-- status  : Definition
-- author  : @Frank Vega
-- created : 2026-12-03T13:21:07.359162+00:00
-- url     : https://prove2.me/theorems/c7720320-55e2-51f2-9e4d-c206c1c27861
-- title:
--   SDP solver work: Sdp Zwick Bridge
-- statement:
--   Part of the formalization toward `PNPMission.bhpz_sdp_solver` (solving the basic semidefinite relaxation of MAX NAE-3SAT): a module of definitions together with their proved supporting lemmas, uploaded unchanged from the mission's Lean code (`Theorems/Lemmas/SdpZwickBridge.lean`).
--
--   Connect the user's exact SDP repair to the proved Zwick analytic bound.
--   `analyticValue` is an analytic surrogate, not a proved Gaussian expectation
--   or an implementation of a polynomial-time rounding machine.
-- source:
--   https://github.com/frankvegadelgado/pnp/blob/p-versus-np/prove2me/mission_goal/Theorems/Lemmas/SdpZwickBridge.lean; repository https://github.com/frankvegadelgado/pnp, branch p-versus-np

/-
Connect the user's exact SDP repair to the proved Zwick analytic bound.
`analyticValue` is an analytic surrogate, not a proved Gaussian expectation
or an implementation of a polynomial-time rounding machine.
-/
import Definitions.hex_57.hex_62.Def_PNPMission_SDP_SdpSolverPreparation
import Definitions.hex_14.hex_9d.Def_PNPMission_SDP_ZwickAnalyticBound
import Mathlib.Data.Rat.Cast.Order

noncomputable section
open PNP.Gadget PNP.Semantics
namespace PNPMission.BHPZLink

theorem local_real_bounds (a b d : ℝ) (h : PNPMission.Zwick.Local a b d) :
    (-1 ≤ a ∧ a ≤ 1) ∧ (-1 ≤ b ∧ b ≤ 1) ∧ (-1 ≤ d ∧ d ≤ 1) := by
  rcases h with ⟨h0,h1,h2,h3⟩
  constructor
  · constructor <;> linarith
  constructor <;> constructor <;> linarith

theorem clauseLocal_real {N : ℕ} (X : Matrix (Fin N) (Fin N) ℚ)
    (i : ℕ) (c : Clause ℕ) (h : ClauseLocal X i c) :
    PNPMission.Zwick.Local (corrA X i c : ℝ) (corrB X i c : ℝ) (corrD X i c : ℝ) := by
  rcases h with ⟨h0,h1,h2,h3⟩
  constructor
  · exact_mod_cast h0
  constructor
  · exact_mod_cast h1
  constructor
  · exact_mod_cast h2
  · exact_mod_cast h3

def analyticClause {N : ℕ} (X : Matrix (Fin N) (Fin N) ℚ) (i : ℕ) (c : Clause ℕ) : ℝ :=
  PNPMission.Zwick.roundedScore (979/1000)
    (corrA X i c : ℝ) (corrB X i c : ℝ) (corrD X i c : ℝ)

def analyticValue {m N : ℕ} (X : Matrix (Fin N) (Fin N) ℚ) (Ψ : Fin m → Clause ℕ) : ℝ :=
  ∑ i : Fin m, analyticClause X i.val (Ψ i)

theorem analyticClause_bound {N : ℕ} (X : Matrix (Fin N) (Fin N) ℚ)
    (i : ℕ) (c : Clause ℕ) (h : ClauseLocal X i c) :
    (9086/10000:ℝ)*(clauseSdp X i c : ℝ) ≤ analyticClause X i c := by
  have hl := clauseLocal_real X i c h
  obtain ⟨ha,hb,hd⟩ := local_real_bounds _ _ _ hl
  have he := PNPMission.Zwick.analytic_bound _ _ _ ha.1 ha.2 hb.1 hb.2 hd.1 hd.2 hl
  simpa [analyticClause, PNPMission.Zwick.score, clauseSdp,
    show (9086/10000:ℝ) = 4543/5000 by norm_num] using he

theorem analyticValue_bound {m : ℕ} (X : Matrix (Fin (3*m)) (Fin (3*m)) ℚ)
    (Ψ : Fin m → Clause ℕ) (hX : Feasible X Ψ) :
    (9086/10000:ℝ)*(sdpVal X Ψ : ℝ) ≤ analyticValue X Ψ := by
  have h : ∑ i : Fin m, (9086/10000:ℝ)*(clauseSdp X i.val (Ψ i) : ℝ) ≤
      ∑ i : Fin m, analyticClause X i.val (Ψ i) :=
    Finset.sum_le_sum (fun i _ => analyticClause_bound X i.val (Ψ i) (hX.2.2.1 i))
  simpa [sdpVal,analyticValue,Finset.mul_sum] using h

namespace SdpRepair

theorem preparedMatrix_analytic_bound {m : ℕ} (Ψ : Fin m → Clause ℕ)
    (hd : ∀ i, Distinct (Ψ i)) (G : Matrix (Fin (3*m)) (Fin (3*m)) ℚ)
    (hG : WeakGramSpec Ψ G) (σ : ℕ → Bool) :
    (45425457/50000000:ℝ)*(naeVal Ψ σ : ℝ) ≤ analyticValue (preparedMatrix Ψ G) Ψ := by
  have hr := preparedMatrix_ratio Ψ hd G hG σ
  have hr' : (9999/10000:ℝ)*(naeVal Ψ σ : ℝ) ≤ (sdpVal (preparedMatrix Ψ G) Ψ : ℝ) := by
    have hh := (Rat.cast_le (K := ℝ)).mpr hr
    simpa only [Rat.cast_mul, Rat.cast_div, Rat.cast_natCast, Rat.cast_ofNat] using hh
  have ha := analyticValue_bound (preparedMatrix Ψ G) Ψ (preparedMatrix_feasible Ψ hd G hG)
  linarith

/-- Every output satisfying the displayed additive score requirement meets
0.908 against each source assignment. This is a conditional value theorem,
not an existence or polynomial-time theorem for such an output. -/
theorem preparedMatrix_output_ratio {m : ℕ} (Ψ : Fin m → Clause ℕ)
    (hd : ∀ i, Distinct (Ψ i)) (G : Matrix (Fin (3*m)) (Fin (3*m)) ℚ)
    (hG : WeakGramSpec Ψ G) (v : ℝ)
    (hv : analyticValue (preparedMatrix Ψ G) Ψ - (m:ℝ)/10000 ≤ v)
    (σ : ℕ → Bool) (hσ : (3/4:ℝ)*(m:ℝ) ≤ (naeVal Ψ σ : ℝ)) :
    (908/1000:ℝ)*(naeVal Ψ σ : ℝ) ≤ v := by
  have h := preparedMatrix_analytic_bound Ψ hd G hG σ
  have hm : (0:ℝ) ≤ (m:ℝ) := Nat.cast_nonneg _
  linarith

end SdpRepair
end PNPMission.BHPZLink


