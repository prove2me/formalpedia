-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Top.TestRest.pair_split
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T11:53:10.158996+00:00
-- url     : https://prove2.me/submissions/a69c3a4b-22c3-432c-8417-5195d521b656

import Mathlib
import Definitions.hex_1b.hex_bf.Def_GroundTheory_HeightsAndTheta_Heights_Antisymmetric_Statements
import Definitions.hex_23.hex_f7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterSt
import Definitions.hex_2f.hex_6d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_MultihomogeneousIdeals_ExistsUniqueStatement
import Definitions.hex_97.hex_c3.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_HeckeSectionsIsotropicCommutatorPairingPower
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterNamed
import Definitions.hex_7d.hex_0b.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_KleimanNefness_KleimanSt
import Definitions.hex_fb.hex_33.Def_GroundTheory_HeightsAndTheta_Heights_RemainderTerms_Imports
import Definitions.hex_51.hex_a8.Def_GroundTheory_HeightsAndTheta_Heights_RemainderTerms_RestAt
import Definitions.hex_c1.hex_5a.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_FlagDegreePowerSumMulZeroStatement
import Definitions.hex_11.hex_c6.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_RemainderTermSummableStatement
import Definitions.hex_2a.hex_0f.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_TestPolynomialShiftTotalStatement
import Definitions.hex_dc.hex_3f.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_TestPolynomialRemainderBound

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo Filter Topology GlobalTheory.CompanionTheory.Ar.Top
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Top GlobalTheory.CompanionTheory.Ar.Top.TestRest
variable {R : Type*} [CommRing R]
namespace GlobalTheory.CompanionTheory.Ar.Top.TestRest
theorem _root_.solution {j k : ℕ} (x : Fin (j + k) → R) :
    ∏ ab ∈ Finset.univ.filter (fun ab : Fin (j + k) × Fin (j + k) =>
        ab.1 < ab.2 ∧ ((ab.1 : ℕ) < j ↔ (ab.2 : ℕ) < j)), (x ab.2 - x ab.1) =
      pairProd (fun a : Fin j => x (Fin.castAdd k a)) *
        pairProd (fun b : Fin k => x (Fin.natAdd j b)) := by
  rw [Finset.prod_filter, Fintype.prod_prod_type, Fin.prod_univ_add]
  unfold pairProd
  congr 1
  · refine Finset.prod_congr rfl fun a _ => ?_
    rw [Fin.prod_univ_add]
    have h2 : ∀ b : Fin k, ¬ ((Fin.castAdd k a) < (Fin.natAdd j b) ∧
        (((Fin.castAdd k a : Fin (j + k)) : ℕ) < j ↔ ((Fin.natAdd j b : Fin (j + k)) : ℕ) < j)) := by
      rintro b ⟨_, h⟩
      have h' : j + (b : ℕ) < j := h.1 a.isLt
      omega
    rw [Finset.prod_eq_one (s := Finset.univ) (fun b _ => if_neg (h2 b)), mul_one]
    refine Finset.prod_congr rfl fun b _ => ?_
    by_cases h : a < b
    · rw [if_pos h, if_pos]
      exact ⟨show (a : ℕ) < (b : ℕ) from h, iff_of_true a.isLt b.isLt⟩
    · rw [if_neg h, if_neg]
      intro h'
      exact h (show (a : ℕ) < (b : ℕ) from h'.1)
  · refine Finset.prod_congr rfl fun a _ => ?_
    rw [Fin.prod_univ_add]
    have h2 : ∀ b : Fin j, ¬ ((Fin.natAdd j a) < (Fin.castAdd k b) ∧
        (((Fin.natAdd j a : Fin (j + k)) : ℕ) < j ↔ ((Fin.castAdd k b : Fin (j + k)) : ℕ) < j)) := by
      rintro b ⟨_, h⟩
      have h' : j + (a : ℕ) < j := h.2 b.isLt
      omega
    rw [Finset.prod_eq_one (s := Finset.univ) (fun b _ => if_neg (h2 b)), one_mul]
    refine Finset.prod_congr rfl fun b _ => ?_
    by_cases h : a < b
    · rw [if_pos h, if_pos]
      have hab : (a : ℕ) < (b : ℕ) := h
      refine ⟨show j + (a : ℕ) < j + (b : ℕ) by omega, ?_⟩
      exact iff_of_false (show ¬ j + (a : ℕ) < j by omega) (show ¬ j + (b : ℕ) < j by omega)
    · rw [if_neg h, if_neg]
      intro h'
      have hab : j + (a : ℕ) < j + (b : ℕ) := h'.1
      exact h (show (a : ℕ) < (b : ℕ) by omega)
end GlobalTheory.CompanionTheory.Ar.Top.TestRest
