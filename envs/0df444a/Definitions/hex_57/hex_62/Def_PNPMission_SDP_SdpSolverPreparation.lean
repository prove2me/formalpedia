-- Prove2me | Definitions.hex_57.hex_62.Def_PNPMission_SDP_SdpSolverPreparation
-- name    : PNPMission_SDP_SdpSolverPreparation
-- status  : Definition
-- author  : @Frank Vega
-- created : 2026-12-03T13:07:48.504307+00:00
-- url     : https://prove2.me/theorems/5762751e-9ef8-5aa9-a1ec-75598422d82c
-- title:
--   SDP solver work: Sdp Solver Preparation
-- statement:
--   Part of the formalization toward `PNPMission.bhpz_sdp_solver` (solving the basic semidefinite relaxation of MAX NAE-3SAT): a module of definitions together with their proved supporting lemmas, uploaded unchanged from the mission's Lean code (`Theorems/Lemmas/SdpSolverPreparation.lean`).
--
--   Canonical indexing and concrete exact-feasibility/error budgets for the SDP
--   solver. These results do not assert existence of a polynomial-time optimizer.
-- source:
--   https://github.com/frankvegadelgado/pnp/blob/p-versus-np/prove2me/mission_goal/Theorems/Lemmas/SdpSolverPreparation.lean; repository https://github.com/frankvegadelgado/pnp, branch p-versus-np

/-
Canonical indexing and concrete exact-feasibility/error budgets for the SDP
solver. These results do not assert existence of a polynomial-time optimizer.
-/
import Definitions.hex_db.hex_02.Def_PNPMission_SDP_SdpRepair

open PNP.Gadget PNP.Semantics
namespace PNPMission.BHPZLink.SdpRepair

theorem occVars_length {m : ℕ} (Ψ : Fin m → Clause ℕ) : (occVars Ψ).length = 3*m := by
  have h : ∀ L : List (Clause ℕ), (L.flatMap vtrip).length = 3*L.length := by
    intro L
    induction L with
    | nil => simp
    | cons c L ih => simp [vtrip, ih]; omega
  rw [occVars_eq, h]
  simp

theorem occName_mem {m : ℕ} (Ψ : Fin m → Clause ℕ) (p : Fin (3*m)) :
    (occVars Ψ).getD p.val 0 ∈ occVars Ψ := by
  have hp : p.val < (occVars Ψ).length := by rw [occVars_length]; exact p.isLt
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hp]
  simp only [Option.getD_some]
  exact List.getElem_mem hp

/-- First-occurrence indexing: repeated names receive the same finite index.
This construction also works on the empty instance without a nonempty axiom. -/
def canonicalIndex {m : ℕ} (Ψ : Fin m → Clause ℕ) (p : Fin (3*m)) : Fin (3*m) :=
  ⟨(occVars Ψ).idxOf ((occVars Ψ).getD p.val 0), by
    simpa only [occVars_length] using List.idxOf_lt_length_of_mem (occName_mem Ψ p)⟩

theorem canonicalIndex_eq_iff {m : ℕ} (Ψ : Fin m → Clause ℕ) (p q : Fin (3*m)) :
    canonicalIndex Ψ p = canonicalIndex Ψ q ↔
      (occVars Ψ).getD p.val 0 = (occVars Ψ).getD q.val 0 := by
  rw [Fin.ext_iff]
  exact List.idxOf_inj (occName_mem Ψ p)

/-- The precisely stated numerical output needed by the repair step.
All tolerances are explicit rational constants. This is an input contract,
not an existence claim or an assumed oracle. -/
structure WeakGramSpec {m : ℕ} (Ψ : Fin m → Clause ℕ)
    (G : Matrix (Fin (3*m)) (Fin (3*m)) ℚ) : Prop where
  diagonal : ∀ k, G k k = 1
  psd : (G.map (fun q : ℚ => (q : ℝ)) +
    (1/100000:ℝ) • (1 : Matrix (Fin (3*m)) (Fin (3*m)) ℝ)).PosSemidef
  localBounds : ∀ i : Fin m, SlackLocal (1/100000)
    (G.submatrix (canonicalIndex Ψ) (canonicalIndex Ψ)) i.val (Ψ i)
  score : ∀ σ : ℕ → Bool, (99999/100000:ℚ)*(naeVal Ψ σ : ℚ) ≤
    sdpVal (G.submatrix (canonicalIndex Ψ) (canonicalIndex Ψ)) Ψ

/-- An explicit rational transform of a weak Gram solution. -/
def preparedMatrix {m : ℕ} (Ψ : Fin m → Clause ℕ)
    (G : Matrix (Fin (3*m)) (Fin (3*m)) ℚ) : Matrix (Fin (3*m)) (Fin (3*m)) ℚ :=
  repairMat G (canonicalIndex Ψ) (1/100000)

theorem preparedMatrix_feasible {m : ℕ} (Ψ : Fin m → Clause ℕ)
    (hd : ∀ i, Distinct (Ψ i)) (G : Matrix (Fin (3*m)) (Fin (3*m)) ℚ)
    (hG : WeakGramSpec Ψ G) : Feasible (preparedMatrix Ψ G) Ψ := by
  exact feasible_rep Ψ hd (canonicalIndex Ψ) (canonicalIndex_eq_iff Ψ) G (1/100000)
    hG.diagonal (1/100000) (1/100000) (by simpa using hG.psd) hG.localBounds
    (by norm_num) (by norm_num) (by norm_num)

theorem preparedMatrix_ratio {m : ℕ} (Ψ : Fin m → Clause ℕ)
    (hd : ∀ i, Distinct (Ψ i)) (G : Matrix (Fin (3*m)) (Fin (3*m)) ℚ)
    (hG : WeakGramSpec Ψ G) (σ : ℕ → Bool) :
    (9999/10000:ℚ)*(naeVal Ψ σ : ℚ) ≤ sdpVal (preparedMatrix Ψ G) Ψ := by
  have h := ratio_rep Ψ hd (canonicalIndex Ψ) (canonicalIndex_eq_iff Ψ) G (1/100000)
    (by norm_num) (by norm_num) (1/100000)
    (by simpa only [show (1-(1/100000:ℚ)) = 99999/100000 by norm_num] using hG.score) σ
  have hn : (0:ℚ) ≤ (naeVal Ψ σ : ℚ) := Nat.cast_nonneg _
  change (9999/10000:ℚ)*(naeVal Ψ σ : ℚ) ≤
    sdpVal (repairMat G (canonicalIndex Ψ) (1/100000)) Ψ
  linarith

/-- Exact solver output specification after repair, conditional on the
explicit weak Gram matrix contract. No computability conclusion is asserted. -/
theorem preparedMatrix_spec {m : ℕ} (Ψ : Fin m → Clause ℕ)
    (hd : ∀ i, Distinct (Ψ i)) (G : Matrix (Fin (3*m)) (Fin (3*m)) ℚ)
    (hG : WeakGramSpec Ψ G) :
    Feasible (preparedMatrix Ψ G) Ψ ∧ ∀ σ : ℕ → Bool,
      (9999/10000:ℚ)*(naeVal Ψ σ : ℚ) ≤ sdpVal (preparedMatrix Ψ G) Ψ :=
  ⟨preparedMatrix_feasible Ψ hd G hG, preparedMatrix_ratio Ψ hd G hG⟩

end PNPMission.BHPZLink.SdpRepair


