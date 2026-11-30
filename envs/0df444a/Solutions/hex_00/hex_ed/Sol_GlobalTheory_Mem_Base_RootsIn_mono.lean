-- Prove2me | solution 1 for GlobalTheory.Mem.Base.RootsIn.mono
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T11:31:25.481195+00:00
-- url     : https://prove2.me/submissions/805e3be3-8993-4c60-bfd6-fdbd9d207d25

import Mathlib
import Definitions.hex_9e.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_Foundations_RootOfUnityEightQMemCoeffGaloisSubfield
import Definitions.hex_a6.hex_64.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsRationalUnitaryDeterminantMapRationalUnitaryTo
import Definitions.hex_65.hex_75.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LFunctionPositiveConductorFourEight
import Definitions.hex_93.hex_41.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__CmCurveGoodOutsidePrimePremises_e87ddea43482082e
import Definitions.hex_a5.hex_a7.Def_Development_AbelianVarietyTheory_BlockTheory_JetGauges_RootValueClassBasis
import Definitions.hex_cd.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FixedCoefficientFieldInComplex
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.L2.Host GlobalTheory.NT GlobalTheory.Published GlobalTheory.Mem.Chr
open scoped nonZeroDivisors IntermediateField
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Base
open Fld
variable (B : Base)
variable (D : FieldDat B.toPre) (C : Chars B.toPre) (c M : ℕ)
variable {B D C c M}
namespace GlobalTheory.Mem.Base
namespace RootsIn
theorem _root_.solution (h : B.RootsIn c M) {c' M' : ℕ} (hc : c' ≤ c) (hM : M' ≤ M) : B.RootsIn c' M' := by
  have key : ∀ {p a a' : ℕ}, p ≠ 0 → a' ≤ a → rootOne (p ^ a) ∈ B.fixedCoefficientFieldInComplex → rootOne (p ^ a') ∈ B.fixedCoefficientFieldInComplex :=
    fun hp ha h => cycField_le_iff.1 ((cycField_mono (pow_ne_zero _ hp) (pow_dvd_pow _ ha)).trans (cycField_le_iff.2 h))
  exact ⟨key (by norm_num) hc h.1, key B.host.pde_prime.ne_zero (by omega) h.2.1,
    key B.host.pde'_prime.ne_zero (by omega) h.2.2⟩
end RootsIn
end GlobalTheory.Mem.Base
