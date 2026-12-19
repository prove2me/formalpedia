-- Prove2me | Definitions.hex_c8.hex_ce.Def_CVQKD_Purification_FiniteEnsemble
-- name    : CVQKD_Purification_FiniteEnsemble
-- status  : Definition
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:21:39.003501+00:00
-- url     : https://prove2.me/theorems/c8ce4cb1-19e9-52db-b434-7349af9e4237
-- title:
--   CVQKD definitions for Purification / FiniteEnsemble
-- statement:
--   This definition module collects the core Lean 4 structures, constants, and structural APIs from `CVQKD.Purification.FiniteEnsemble` within the formalization of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*. Specifically, it provides `Flag`, `PhysicalEnsemble`, `ensembleMatrix`, `fallbackFlag`, `fixedEnsemble`, `fixedEnsemble_channel`, `flag_nonempty`, `physicalEnsemble_exists` (8 declarations in total).
--
--   Mathematically, these definitions belong to the purification, Haar twirling, and completely positive map constructions layer of the finite-key discrete-modulation CVQKD security proof via the Gaussian de Finetti reduction, supplying reusable interfaces imported by downstream lemmas and the end-to-end composable security theorems.
--
--   **Formalization Note:** Extracted verbatim from `CVQKD.Purification.FiniteEnsemble` in `aleverrier/dm-cvqkd` (commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f`). All declarations are sorry-free and depend only on standard Lean/Mathlib foundations. Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Purification/FiniteEnsemble.lean#L8-L40

import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_be.hex_16.Def_CVQKD_Invariant_Definitions
import Definitions.hex_a2.hex_f8.Def_CVQKD_Purification_ABAction
import Definitions.hex_73.hex_fd.Def_CVQKD_Purification_OccupationCutoff

noncomputable section
open scoped BigOperators Matrix.Norms.L2Operator
namespace CVQKD.Purification
open CVQKD.Invariant Matrix

/-- One exact ensemble chosen for the finite physical channel, before any
input state or adversarial output Hilbert space is supplied. -/
structure PhysicalEnsemble (n K : ℕ) where
  size : ℕ
  size_pos : 0 < size
  unitary : Fin size → ModeUnitary n
  weight : Fin size → ℝ
  weight_nonneg : ∀ j, 0 ≤ weight j
  weight_sum : ∑ j, weight j = 1
  channel_identity : ∀ M : Matrix (ABIndex n K) (ABIndex n K) ℂ,
    physicalTwirl n K M = ∑ j, weight j •
      ((abCutoffRepresentation n K (unitary j)).val * M *
        (abCutoffRepresentation n K (unitary j)).valᴴ)

theorem physicalEnsemble_exists (n K : ℕ) : Nonempty (PhysicalEnsemble n K) := by
  obtain ⟨m, hm, U, p, hp, hp1, h⟩ := physicalTwirl_uniform_finite n K
  exact ⟨⟨m, hm, U, p, hp, hp1, h⟩⟩

def fixedEnsemble (n K : ℕ) : PhysicalEnsemble n K := Classical.choice (physicalEnsemble_exists n K)

abbrev Flag (n K : ℕ) := Fin (fixedEnsemble n K).size

def fallbackFlag (n K : ℕ) : Flag n K := ⟨0, (fixedEnsemble n K).size_pos⟩

instance flag_nonempty (n K : ℕ) : Nonempty (Flag n K) := ⟨fallbackFlag n K⟩

def ensembleMatrix (n K : ℕ) (j : Flag n K) : Matrix (ABIndex n K) (ABIndex n K) ℂ :=
  (abCutoffRepresentation n K ((fixedEnsemble n K).unitary j)).val

theorem fixedEnsemble_channel (n K : ℕ) (M : Matrix (ABIndex n K) (ABIndex n K) ℂ) :
    physicalTwirl n K M = ∑ j : Flag n K, ((fixedEnsemble n K).weight j : ℂ) •
      (ensembleMatrix n K j * M * (ensembleMatrix n K j)ᴴ) := by
  simpa only [Complex.coe_smul, ensembleMatrix] using (fixedEnsemble n K).channel_identity M

end CVQKD.Purification


