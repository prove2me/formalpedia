-- Prove2me | Definitions.hex_0e.hex_04.Def_CVQKD_Invariant_DiagonalWeights
-- name    : CVQKD_Invariant_DiagonalWeights
-- status  : Definition
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:19:17.759305+00:00
-- url     : https://prove2.me/theorems/0e04280d-d489-5ccb-950f-a81f77fad92d
-- title:
--   CVQKD definitions for Invariant / DiagonalWeights
-- statement:
--   This definition module collects the core Lean 4 structures, constants, and structural APIs from `CVQKD.Invariant.DiagonalWeights` within the formalization of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*. Specifically, it provides `cDegree`, `dDegree`, `rowPhase`, `variableScaling` (4 declarations in total).
--
--   Mathematically, these definitions belong to the unitary and symplectic invariance lemmas on multi-mode bosonic spaces layer of the finite-key discrete-modulation CVQKD security proof via the Gaussian de Finetti reduction, supplying reusable interfaces imported by downstream lemmas and the end-to-end composable security theorems.
--
--   **Formalization Note:** Extracted verbatim from `CVQKD.Invariant.DiagonalWeights` in `aleverrier/dm-cvqkd` (commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f`). All declarations are sorry-free and depend only on standard Lean/Mathlib foundations. Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Invariant/DiagonalWeights.lean#L11-L53

import Definitions.hex_4a.hex_5a.Def_CVQKD_Fock_FiniteCoherent
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_be.hex_16.Def_CVQKD_Invariant_Definitions
import Definitions.hex_63.hex_ab.Def_CVQKD_Invariant_PhotonSectors
import Definitions.hex_86.hex_e7.Def_CVQKD_Resolution_KernelFourier

set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped BigOperators ComplexConjugate Classical
namespace CVQKD.Invariant
open CVQKD.Fock CVQKD.Resolution MvPolynomial
variable {M : Type*} [Fintype M] [DecidableEq M]

def variableScaling (a : M → ℂ) : MvPolynomial M ℂ →ₐ[ℂ] MvPolynomial M ℂ :=
  aeval (fun i => a i • X i)

def cDegree (n : ℕ) (d : Occupation (PhysicalModes n)) (r : Fin n) : ℕ :=
  ∑ i : Fin 2, d (Sum.inl (r,i))

def dDegree (n : ℕ) (d : Occupation (PhysicalModes n)) (r : Fin n) : ℕ :=
  ∑ j : Fin 2, d (Sum.inr (r,j))

def rowPhase (n : ℕ) (r : Fin n) (z : ℂ) (hz : ‖z‖ = 1) : ModeUnitary n :=
  ⟨Matrix.diagonal (fun s => if s = r then z else 1), by
    rw [Matrix.mem_unitaryGroup_iff']
    simp only [Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose,
      Matrix.diagonal_mul_diagonal]
    have h (s : Fin n) : star (if s = r then z else 1) * (if s = r then z else 1) = 1 := by
      split_ifs
      · simp only [Complex.star_def, Complex.conj_mul', hz, one_pow, Complex.ofReal_one]
      · simp
    ext s t
    by_cases hst : s = t
    · subst t
      simpa only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq, Pi.star_apply] using h s
    · simp [hst]⟩

end CVQKD.Invariant


