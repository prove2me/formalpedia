-- Prove2me | Definitions.hex_be.hex_16.Def_CVQKD_Invariant_Definitions
-- name    : CVQKD_Invariant_Definitions
-- status  : Definition
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:16:25.039602+00:00
-- url     : https://prove2.me/theorems/be16c302-56cf-5a27-a80c-8e47161bdf4a
-- title:
--   CVQKD definitions for Invariant / Definitions
-- statement:
--   This definition module collects the core Lean 4 structures, constants, and structural APIs from `CVQKD.Invariant.Definitions` within the formalization of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*. Concrete objects for the passive-action milestone. No fixed-space identification is built into any definition. Extension correctness, isometry and the action laws are separate proof obligations. Specifically, it provides `ModeUnitary`, `fixedSpace`, `passiveAction`, `passiveMatrix`, `physicalPhotonCutoff`, `physicalPhotonSector` (6 declarations in total).
--
--   Mathematically, these definitions belong to the unitary and symplectic invariance lemmas on multi-mode bosonic spaces layer of the finite-key discrete-modulation CVQKD security proof via the Gaussian de Finetti reduction, supplying reusable interfaces imported by downstream lemmas and the end-to-end composable security theorems.
--
--   **Formalization Note:** Extracted verbatim from `CVQKD.Invariant.Definitions` in `aleverrier/dm-cvqkd` (commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f`). All declarations are sorry-free and depend only on standard Lean/Mathlib foundations. Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Invariant/Definitions.lean#L15-L40

import Definitions.hex_45.hex_90.Def_CVQKD_Fock_CopyTensor
import Definitions.hex_4a.hex_5a.Def_CVQKD_Fock_FiniteCoherent
import Definitions.hex_76.hex_de.Def_CVQKD_Fock_Gram
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_b6.hex_e1.Def_CVQKD_Fock_Summability
import Definitions.hex_54.hex_13.Def_CVQKD_Operator_Definitions
import Definitions.hex_df.hex_24.Def_CVQKD_Resolution_SectorProjection
import Definitions.hex_32.hex_ae.Def_CVQKD_Resolution_Sectors
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.LinearAlgebra.UnitaryGroup

/-! Concrete objects for the passive-action milestone. No fixed-space
identification is built into any definition. Extension correctness, isometry
and the action laws are separate proof obligations. -/
noncomputable section
open scoped BigOperators ComplexConjugate
namespace CVQKD.Invariant
open CVQKD.Fock CVQKD.Resolution

abbrev ModeUnitary (n : ℕ) := Matrix.unitaryGroup (Fin n) ℂ

/-- Column-ket matrix: U on c, entrywise conjugate U on d. -/
def passiveMatrix (n : ℕ) (U : Matrix (Fin n) (Fin n) ℂ) :
    Matrix (PhysicalModes n) (PhysicalModes n) ℂ :=
  Matrix.fromBlocks (Matrix.kronecker U (1 : Matrix (Fin 2) (Fin 2) ℂ)) 0 0
    (Matrix.kronecker (U.map (starRingEnd ℂ)) (1 : Matrix (Fin 2) (Fin 2) ℂ))

/-- Dense polynomial extension of the literal one-particle ket substitution.
Its agreement with finite polynomials is proved, not assumed in this definition. -/
def passiveAction (n : ℕ) (U : ModeUnitary n) : PhysicalSpace n →L[ℂ] PhysicalSpace n :=
  (polynomialVector.comp (linearSubstitution (passiveMatrix n U)).toLinearMap).extendOfNorm
    polynomialVector

/-- Fixed vectors are defined by all actual U(n) elements, independently of pairs. -/
def fixedSpace (n : ℕ) : Submodule ℂ (PhysicalSpace n) :=
  ⨅ U : ModeUnitary n, LinearMap.ker ((passiveAction n U).toLinearMap - LinearMap.id)

def physicalPhotonSector (n q : ℕ) : Submodule ℂ (PhysicalSpace n) :=
  occupationDegreeSubspace (fun d : Occupation (PhysicalModes n) => d.degree) q

def physicalPhotonCutoff (n Q : ℕ) : PhysicalSpace n →L[ℂ] PhysicalSpace n :=
  occupationProjection (fun d : Occupation (PhysicalModes n) => d.degree ≤ Q)

end CVQKD.Invariant


