-- Prove2me | Definitions.hex_06.hex_b2.Def_PNPMission_SDP_SdpOracleIntegration
-- name    : PNPMission_SDP_SdpOracleIntegration
-- status  : Definition
-- author  : @Frank Vega
-- created : 2026-12-03T13:15:34.903147+00:00
-- url     : https://prove2.me/theorems/06b2910e-47ca-5b55-9d2d-7f434fe3182f
-- title:
--   SDP solver work: Sdp Oracle Integration
-- statement:
--   Part of the formalization toward `PNPMission.bhpz_sdp_solver` (solving the basic semidefinite relaxation of MAX NAE-3SAT): a module of definitions together with their proved supporting lemmas, uploaded unchanged from the mission's Lean code (`Theorems/Lemmas/SdpOracleIntegration.lean`).
--
--   Executable weak-feasibility checks for the exact mission relaxation.
--   No objective optimizer or polynomial-time TM2 implementation is asserted.
-- source:
--   https://github.com/frankvegadelgado/pnp/blob/p-versus-np/prove2me/mission_goal/Theorems/Lemmas/SdpOracleIntegration.lean; repository https://github.com/frankvegadelgado/pnp, branch p-versus-np

/- Executable weak-feasibility checks for the exact mission relaxation.
No objective optimizer or polynomial-time TM2 implementation is asserted. -/
import Definitions.hex_15.hex_9f.Def_PNPMission_SDP_SdpSeparation
import Definitions.hex_57.hex_62.Def_PNPMission_SDP_SdpSolverPreparation

open PNP.Gadget PNP.Semantics
namespace PNPMission.BHPZLink.SdpRepair

def slackLocalCheck {N : ℕ} (δ : ℚ) (X : Matrix (Fin N) (Fin N) ℚ)
    (i : ℕ) (c : Clause ℕ) : Bool :=
  decide (-1-δ ≤ corrA X i c+corrB X i c+corrD X i c) &&
  decide (-1-δ ≤ corrA X i c-corrB X i c-corrD X i c) &&
  decide (-1-δ ≤ -corrA X i c+corrB X i c-corrD X i c) &&
  decide (-1-δ ≤ -corrA X i c-corrB X i c+corrD X i c)

theorem slackLocalCheck_iff {N : ℕ} (δ : ℚ) (X : Matrix (Fin N) (Fin N) ℚ)
    (i : ℕ) (c : Clause ℕ) : slackLocalCheck δ X i c = true ↔ SlackLocal δ X i c := by
  simp only [slackLocalCheck,Bool.and_eq_true,decide_eq_true_eq,SlackLocal]
  tauto

def weakCheck {m : ℕ} (Ψ : Fin m → Clause ℕ)
    (G : Matrix (Fin (3*m)) (Fin (3*m)) ℚ) (hs : ∀ i j, G i j=G j i) : Bool :=
  (List.finRange (3*m)).all (fun i => decide (G i i=1)) &&
  (List.finRange m).all (fun i => slackLocalCheck (1/100000)
    (G.submatrix (canonicalIndex Ψ) (canonicalIndex Ψ)) i.val (Ψ i)) &&
  RationalPsd.isPsd (RationalPsd.shift G (1/100000)) (RationalPsd.shift_symmetric G hs _)

/-- Exact meaning of the executable weak-feasibility check. Objective
quality is deliberately absent: feasibility alone does not optimize the SDP. -/
theorem weakCheck_iff {m : ℕ} (Ψ : Fin m → Clause ℕ)
    (G : Matrix (Fin (3*m)) (Fin (3*m)) ℚ) (hs : ∀ i j, G i j=G j i) :
    weakCheck Ψ G hs = true ↔
      (∀ i, G i i=1) ∧
      (∀ i : Fin m, SlackLocal (1/100000)
        (G.submatrix (canonicalIndex Ψ) (canonicalIndex Ψ)) i.val (Ψ i)) ∧
      (G.map (fun q : ℚ => (q : ℝ))+
        (1/100000:ℝ) • (1 : Matrix (Fin (3*m)) (Fin (3*m)) ℝ)).PosSemidef := by
  simp only [weakCheck,Bool.and_eq_true,List.all_eq_true]
  simp only [List.mem_finRange,true_implies,decide_eq_true_eq,slackLocalCheck_iff,
    RationalPsd.isPsd_eq_true_iff,RationalPsd.cast_shift]
  norm_num
  tauto

/-- A weak feasibility certificate plus a separately proved objective bound
supplies the complete weak Gram contract used by exact repair. -/
theorem weakGram_of_check {m : ℕ} (Ψ : Fin m → Clause ℕ)
    (G : Matrix (Fin (3*m)) (Fin (3*m)) ℚ) (hs : ∀ i j, G i j=G j i)
    (hc : weakCheck Ψ G hs=true)
    (hscore : ∀ σ : ℕ → Bool, (99999/100000:ℚ)*(naeVal Ψ σ : ℚ) ≤
      sdpVal (G.submatrix (canonicalIndex Ψ) (canonicalIndex Ψ)) Ψ) : WeakGramSpec Ψ G := by
  obtain ⟨hdiag,hloc,hpsd⟩ := (weakCheck_iff Ψ G hs).mp hc
  exact ⟨hdiag,hpsd,hloc,hscore⟩

/-- The repaired matrix from an accepted weak-feasibility query meets the
mission's exact feasibility condition, regardless of objective quality. -/
theorem preparedMatrix_feasible_of_check {m : ℕ} (Ψ : Fin m → Clause ℕ)
    (hd : ∀ i, Distinct (Ψ i)) (G : Matrix (Fin (3*m)) (Fin (3*m)) ℚ)
    (hs : ∀ i j, G i j=G j i) (hc : weakCheck Ψ G hs=true) :
    Feasible (preparedMatrix Ψ G) Ψ := by
  obtain ⟨hdiag,hloc,hpsd⟩ := (weakCheck_iff Ψ G hs).mp hc
  exact feasible_rep Ψ hd (canonicalIndex Ψ) (canonicalIndex_eq_iff Ψ) G (1/100000)
    hdiag (1/100000) (1/100000) (by simpa using hpsd) hloc
    (by norm_num) (by norm_num) (by norm_num)

end PNPMission.BHPZLink.SdpRepair


