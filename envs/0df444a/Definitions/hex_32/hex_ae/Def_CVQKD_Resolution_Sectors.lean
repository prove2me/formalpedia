-- Prove2me | Definitions.hex_32.hex_ae.Def_CVQKD_Resolution_Sectors
-- name    : CVQKD_Resolution_Sectors
-- status  : Definition
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:08:50.396197+00:00
-- url     : https://prove2.me/theorems/32aeb790-5a14-590b-a48a-c4a7792e9ea1
-- title:
--   CVQKD definitions for Resolution / Sectors
-- statement:
--   This definition module collects the core Lean 4 structures, constants, and structural APIs from `CVQKD.Resolution.Sectors` within the formalization of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*. Specifically, it provides `PairMultiplicity`, `PhysicalSpace`, `matrixBall`, `normalizedCutoff`, `normalizedSector`, `pairCutoff`, `pairCutoff_eq_finsetSup`, `pairCutoff_finiteDimensional`, `pairMonomial`, `pairMonomial_mem_pairSector`, and 4 further auxiliary declarations (14 declarations in total).
--
--   Mathematically, these definitions belong to the phase-space resolution of the identity and coherent-state integration formulas layer of the finite-key discrete-modulation CVQKD security proof via the Gaussian de Finetti reduction, supplying reusable interfaces imported by downstream lemmas and the end-to-end composable security theorems.
--
--   **Formalization Note:** Extracted verbatim from `CVQKD.Resolution.Sectors` in `aleverrier/dm-cvqkd` (commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f`). All declarations are sorry-free and depend only on standard Lean/Mathlib foundations. Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Resolution/Sectors.lean#L13-L71

import Definitions.hex_0b.hex_19.Def_CVQKD_Fock_Coherent
import Definitions.hex_4a.hex_5a.Def_CVQKD_Fock_FiniteCoherent
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_7e.hex_81.Def_CVQKD_Fock_Spectrum
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.LinearAlgebra.DFinsupp

noncomputable section
open scoped BigOperators ComplexOrder
open MvPolynomial

namespace CVQKD.Resolution
open CVQKD.Fock

abbrev PhysicalSpace (n : ℕ) := Space (PhysicalModes n)
abbrev PairMultiplicity := Fin 2 × Fin 2 → ℕ

def pairMonomial (n : ℕ) (m : PairMultiplicity) : PhysicalSpace n :=
  polynomialVector (∏ ij : Fin 2 × Fin 2, pairPolynomial n ij.1 ij.2 ^ m ij)

def pairSector (n k : ℕ) : Submodule ℂ (PhysicalSpace n) :=
  Submodule.span ℂ {v | ∃ m : PairMultiplicity,
    (∑ ij : Fin 2 × Fin 2, m ij) = k ∧ v = pairMonomial n m}

def pairCutoff (n K : ℕ) : Submodule ℂ (PhysicalSpace n) :=
  ⨆ k, ⨆ (_ : k ≤ K), pairSector n k

def matrixBall : Set ParameterMatrix :=
  {A | (1 - A * A.conjTranspose).PosDef}

def normalizedSector (n k : ℕ) (A : ParameterMatrix) : PhysicalSpace n :=
  (Real.sqrt (normalizingDeterminant A)) ^ n • coherentSector n k A

def sectorMatrixElement (n k l : ℕ) (u v : PhysicalSpace n)
    (A : ParameterMatrix) : ℂ :=
  inner ℂ u (normalizedSector n k A) * inner ℂ (normalizedSector n l A) v

def normalizedCutoff (n K : ℕ) (A : ParameterMatrix) : PhysicalSpace n :=
  ∑ k ∈ Finset.range (K + 1), normalizedSector n k A

theorem pairMonomial_mem_pairSector (n k : ℕ) (m : PairMultiplicity)
    (hm : ∑ ij, m ij = k) : pairMonomial n m ∈ pairSector n k :=
  Submodule.subset_span ⟨m, hm, rfl⟩

 theorem multiplicities_finite (k : ℕ) :
    Set.Finite {m : PairMultiplicity | ∑ ij, m ij = k} := by
  let e := Sym.equivNatSumOfFintype (Fin 2 × Fin 2) k
  have : Finite {m : PairMultiplicity // ∑ ij, m ij = k} :=
    Finite.of_equiv (Sym (Fin 2 × Fin 2) k) e
  exact Set.finite_def.mpr ⟨Fintype.ofFinite {m : PairMultiplicity // ∑ ij, m ij = k}⟩

instance pairSector_finiteDimensional (n k : ℕ) : FiniteDimensional ℂ (pairSector n k) := by
  apply FiniteDimensional.span_of_finite
  have h := (multiplicities_finite k).image (pairMonomial n)
  convert h using 1
  ext v
  simp only [Set.mem_ofPred_eq, Set.mem_image]
  constructor
  · rintro ⟨m, hm, rfl⟩
    exact ⟨m, hm, rfl⟩
  · rintro ⟨m, hm, rfl⟩
    exact ⟨m, hm, rfl⟩

theorem pairCutoff_eq_finsetSup (n K : ℕ) :
    pairCutoff n K = (Finset.range (K + 1)).sup (pairSector n) := by
  simp only [pairCutoff, Finset.sup_eq_iSup, Finset.mem_range, Nat.lt_succ_iff]

instance pairCutoff_finiteDimensional (n K : ℕ) : FiniteDimensional ℂ (pairCutoff n K) := by
  rw [pairCutoff_eq_finsetSup]
  infer_instance

end CVQKD.Resolution


