-- Prove2me | solution 1 for GlobalTheory.BaseRing.isIntegrallyClosed_RZ_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T23:15:20.689145+00:00
-- url     : https://prove2.me/submissions/49441bba-3e9c-4ad4-9c95-ffef324b7a0d

import Mathlib
import Definitions.hex_f7.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IsDomainAndIsIntegrallyClosedAtPrimeOfSmoothOfCo
import Definitions.hex_79.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsEquivalenceFiniteEtaleBaseChangeResidueField
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_66.hex_5a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RigidSys
import Definitions.hex_6a.hex_f4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_Splits
import Definitions.hex_42.hex_3e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GtBaseChangeSt
import Definitions.hex_92.hex_3e.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_AuxiliaryInertOddPrime
import Definitions.hex_7a.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_CmModelCoefficientInclusionsEtaleOpenImmersion
import Theorems.hex_e2.hex_77.Thm_GlobalTheory_BaseRing_away_of_closure
import Theorems.hex_ed.hex_8f.Thm_GlobalTheory_BaseRing_isIntegrallyClosed_closure
import Theorems.hex_8c.hex_0a.Thm_GlobalTheory_BaseRing_zeta_pow

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct Pointwise
open GlobalTheory.Models
noncomputable section
open GlobalTheory GlobalTheory.BaseRing
variable {E : Type} [Field E] [NumberField E] [IsCMField E] (H : Host E)
namespace GlobalTheory.BaseRing
theorem _root_.solution {S : ℕ} (hS : 0 < S) : IsIntegrallyClosed (RZ H S 1) := by
  have h0 := isIntegrallyClosed_closure H.d H.d_prime (by have := H.d_mod; omega) H.rt0 H.sqrt_neg_disc_sq
  have hle : Subring.closure {(1 + H.rt0) / 2} ≤ RZ H S 1 :=
    Subring.closure_le.mpr (by rintro g rfl; exact w_mem H _ _)
  have hS0 : (S : ℂ) ≠ 0 := by exact_mod_cast hS.ne'
  letI := (Subring.inclusion hle).toAlgebra
  have hloc := away_of_closure hle (S : Subring.closure {(1 + H.rt0) / 2}) (by simpa using hS.ne')
    (by simpa using inv_mem H S 1) _ rfl (by
      rintro g (rfl | rfl | rfl)
      · exact Or.inl (Subring.subset_closure rfl)
      · exact Or.inr (by simp)
      · left
        have := zeta_pow 1 one_pos
        rw [pow_one] at this
        rw [this]
        exact Subring.one_mem _)
  refine isIntegrallyClosed_of_isLocalization (RZ H S 1)
    (Submonoid.powers (S : Subring.closure {(1 + H.rt0) / 2})) ?_
  exact powers_le_nonZeroDivisors_of_noZeroDivisors (by exact_mod_cast hS.ne')
end GlobalTheory.BaseRing
