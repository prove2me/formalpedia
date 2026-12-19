-- Prove2me | Definitions.hex_df.hex_24.Def_CVQKD_Resolution_SectorProjection
-- name    : CVQKD_Resolution_SectorProjection
-- status  : Definition
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:13:20.849659+00:00
-- url     : https://prove2.me/theorems/df2469cb-4a7b-575a-b2e2-9f6e7b90feae
-- title:
--   CVQKD definitions for Resolution / SectorProjection
-- statement:
--   This definition module collects the core Lean 4 structures, constants, and structural APIs from `CVQKD.Resolution.SectorProjection` within the formalization of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*. Specifically, it provides `coherentSector_mem_pairSector`, `normalizedCutoff_mem_pairCutoff`, `normalizedSector_mem_pairSector`, `pairCutoffProjection`, `pairCutoff_decomposition`, `pairSectorProjection`, `pairSector_le_pairCutoff` (7 declarations in total).
--
--   Mathematically, these definitions belong to the phase-space resolution of the identity and coherent-state integration formulas layer of the finite-key discrete-modulation CVQKD security proof via the Gaussian de Finetti reduction, supplying reusable interfaces imported by downstream lemmas and the end-to-end composable security theorems.
--
--   **Formalization Note:** Extracted verbatim from `CVQKD.Resolution.SectorProjection` in `aleverrier/dm-cvqkd` (commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f`). All declarations are sorry-free and depend only on standard Lean/Mathlib foundations. Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Resolution/SectorProjection.lean#L11-L104

import Definitions.hex_4d.hex_78.Def_CVQKD_Fock_Coupling
import Definitions.hex_4a.hex_5a.Def_CVQKD_Fock_FiniteCoherent
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_7e.hex_81.Def_CVQKD_Fock_Spectrum
import Definitions.hex_32.hex_ae.Def_CVQKD_Resolution_Sectors
import Mathlib.Data.Nat.Choose.Multinomial

noncomputable section
open scoped BigOperators ComplexOrder
open MvPolynomial

namespace CVQKD.Resolution
open CVQKD.Fock

theorem coherentSector_mem_pairSector (n k : ℕ) (A : ParameterMatrix) :
    coherentSector n k A ∈ pairSector n k := by
  classical
  unfold coherentSector
  apply Submodule.smul_mem
  rw [coupling_copyMatrix]
  have hsum : (∑ i, ∑ j, A i j • pairPolynomial n i j) =
      ∑ ij : Fin 2 × Fin 2, A ij.1 ij.2 • pairPolynomial n ij.1 ij.2 := by
    simp only [Fintype.sum_prod_type]
  rw [hsum]
  rw [Finset.sum_pow_eq_sum_piAntidiag, map_sum]
  apply Submodule.sum_mem
  intro m hm
  have hmk : ∑ ij : Fin 2 × Fin 2, m ij = k := (Finset.mem_piAntidiag.mp hm).1
  have heq : polynomialVector
      ((Nat.multinomial Finset.univ m : MvPolynomial (PhysicalModes n) ℂ) *
        ∏ ij : Fin 2 × Fin 2, (A ij.1 ij.2 • pairPolynomial n ij.1 ij.2) ^ m ij) =
      ((Nat.multinomial Finset.univ m : ℂ) * ∏ ij : Fin 2 × Fin 2, A ij.1 ij.2 ^ m ij) •
        pairMonomial n m := by
    simp only [smul_pow, Finset.prod_smul, ← C_eq_coe_nat, ← smul_eq_C_mul,
      map_smul, smul_smul, pairMonomial]
  rw [heq]
  exact Submodule.smul_mem _ _ (pairMonomial_mem_pairSector n k m hmk)

theorem normalizedSector_mem_pairSector (n k : ℕ) (A : ParameterMatrix) :
    normalizedSector n k A ∈ pairSector n k := by
  unfold normalizedSector
  rw [RCLike.real_smul_eq_coe_smul (K := ℂ)]
  exact Submodule.smul_mem _ _ (coherentSector_mem_pairSector n k A)

def pairSectorProjection (n k : ℕ) : PhysicalSpace n →L[ℂ] PhysicalSpace n :=
  (pairSector n k).starProjection

theorem pairSector_le_pairCutoff (n K k : ℕ) (hk : k ≤ K) :
    pairSector n k ≤ pairCutoff n K :=
  le_iSup_of_le k (le_iSup_of_le hk le_rfl)

theorem pairCutoff_decomposition (n K : ℕ) (u : PhysicalSpace n)
    (hu : u ∈ pairCutoff n K) :
    ∃ v : ℕ → PhysicalSpace n, (∀ k, v k ∈ pairSector n k) ∧
      (∑ k ∈ Finset.range (K + 1), v k) = u := by
  have hu' : u ∈ ⨆ k ∈ Finset.range (K + 1), pairSector n k := by
    simpa only [pairCutoff, Finset.mem_range, Nat.lt_succ_iff] using hu
  obtain ⟨v, hv⟩ := (Submodule.mem_iSup_finset_iff_exists_sum (pairSector n) u).mp hu'
  exact ⟨fun k => v k, fun k => (v k).property, hv⟩

theorem normalizedCutoff_mem_pairCutoff (n K : ℕ) (A : ParameterMatrix) :
    normalizedCutoff n K A ∈ pairCutoff n K := by
  apply Submodule.sum_mem
  intro k hk
  exact pairSector_le_pairCutoff n K k (by simpa only [Finset.mem_range, Nat.lt_succ_iff] using hk)
    (normalizedSector_mem_pairSector n k A)

def pairCutoffProjection (n K : ℕ) : PhysicalSpace n →L[ℂ] PhysicalSpace n :=
  (pairCutoff n K).starProjection

end CVQKD.Resolution


