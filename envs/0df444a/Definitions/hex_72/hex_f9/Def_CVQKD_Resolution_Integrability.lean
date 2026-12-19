-- Prove2me | Definitions.hex_72.hex_f9.Def_CVQKD_Resolution_Integrability
-- name    : CVQKD_Resolution_Integrability
-- status  : Definition
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:13:42.053196+00:00
-- url     : https://prove2.me/theorems/72f9b0c0-0e58-57d2-959c-4c17bb209802
-- title:
--   CVQKD definitions for Resolution / Integrability
-- statement:
--   This definition module collects the core Lean 4 structures, constants, and structural APIs from `CVQKD.Resolution.Integrability` within the formalization of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*. Specifically, it provides `coherentSector_finite_expansion`, `continuous_coherentSector`, `continuous_normalizedSector`, `continuous_rawSectorMatrixElement`, `continuous_sectorMatrixElement`, `manuscriptDensity`, `manuscriptDensity_nonneg`, `measurable_manuscriptDensity`, `rawSectorMatrixElement` (9 declarations in total).
--
--   Mathematically, these definitions belong to the phase-space resolution of the identity and coherent-state integration formulas layer of the finite-key discrete-modulation CVQKD security proof via the Gaussian de Finetti reduction, supplying reusable interfaces imported by downstream lemmas and the end-to-end composable security theorems.
--
--   **Formalization Note:** Extracted verbatim from `CVQKD.Resolution.Integrability` in `aleverrier/dm-cvqkd` (commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f`). All declarations are sorry-free and depend only on standard Lean/Mathlib foundations. Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Resolution/Integrability.lean#L11-L69

import Definitions.hex_4a.hex_5a.Def_CVQKD_Fock_FiniteCoherent
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_7e.hex_81.Def_CVQKD_Fock_Spectrum
import Definitions.hex_72.hex_9d.Def_CVQKD_Gaussian_RadialTail
import Definitions.hex_c0.hex_3f.Def_CVQKD_Resolution_Measure
import Definitions.hex_32.hex_ae.Def_CVQKD_Resolution_Sectors

set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped BigOperators ComplexOrder Matrix.Norms.Elementwise CVQKD.Resolution
open MeasureTheory Matrix Set
namespace CVQKD.Resolution
open CVQKD.Fock

theorem coherentSector_finite_expansion (n k : ℕ) (A : ParameterMatrix) :
    coherentSector n k A = (k.factorial : ℂ)⁻¹ •
      ∑ p : Fin k → Fin 2 × Fin 2,
        (∏ i, A (p i).1 (p i).2) •
          polynomialVector (∏ i, pairPolynomial n (p i).1 (p i).2) := by
  rw [coherentSector_literal]
  rw [← Fintype.sum_prod_type (fun ij : Fin 2 × Fin 2 => A ij.1 ij.2 • pairPolynomial n ij.1 ij.2), Fintype.sum_pow]
  simp only [Finset.prod_smul, map_sum, map_smul]

@[fun_prop] theorem continuous_coherentSector (n k : ℕ) :
    Continuous (coherentSector n k) := by
  change Continuous (fun A : ParameterMatrix => coherentSector n k A)
  simp_rw [coherentSector_finite_expansion]
  fun_prop

@[fun_prop] theorem continuous_normalizedSector (n k : ℕ) :
    Continuous (normalizedSector n k) := by
  unfold normalizedSector
  exact ((continuous_normalizingDeterminant.sqrt).pow n).smul (continuous_coherentSector n k)

@[fun_prop] theorem continuous_sectorMatrixElement (n k l : ℕ) (u v : PhysicalSpace n) :
    Continuous (sectorMatrixElement n k l u v) := by
  unfold sectorMatrixElement
  exact (continuous_const.inner (continuous_normalizedSector n k)).mul
    ((continuous_normalizedSector n l).inner continuous_const)

/-- The unnormalised finite-sector scalar polynomial. -/
def rawSectorMatrixElement (n k l : ℕ) (u v : PhysicalSpace n)
    (A : ParameterMatrix) : ℂ :=
  inner ℂ u (coherentSector n k A) * inner ℂ (coherentSector n l A) v

@[fun_prop] theorem continuous_rawSectorMatrixElement (n k l : ℕ) (u v : PhysicalSpace n) :
    Continuous (rawSectorMatrixElement n k l u v) := by
  unfold rawSectorMatrixElement
  exact (continuous_const.inner (continuous_coherentSector n k)).mul
    ((continuous_coherentSector n l).inner continuous_const)

/-- The literal real Radon--Nikodym density before `ENNReal.ofReal`. -/
def manuscriptDensity (n : ℕ) (A : ParameterMatrix) : ℝ :=
  Gaussian.aN n / Real.pi ^ 4 * (normalizingDeterminant A)⁻¹ ^ 4

theorem measurable_manuscriptDensity (n : ℕ) : Measurable (manuscriptDensity n) := by
  unfold manuscriptDensity
  exact measurable_const.mul ((continuous_normalizingDeterminant.measurable.inv).pow_const 4)

theorem manuscriptDensity_nonneg {n : ℕ} (hn : 4 ≤ n) (A : ParameterMatrix) :
    0 ≤ manuscriptDensity n A := by
  exact mul_nonneg (div_nonneg (Gaussian.aN_nonneg hn) (pow_nonneg Real.pi_pos.le _))
    (by positivity)

end CVQKD.Resolution


