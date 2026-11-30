-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.CasimirDS.isE_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T00:54:22.438898+00:00
-- url     : https://prove2.me/submissions/d96a959a-eca7-4cce-88b9-65d328b91b60

import Mathlib
import Definitions.hex_47.hex_f9.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_AdmissibleSmoothVectors_AdmissibleOfIwasawa
import Definitions.hex_32.hex_12.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_QuantumDeterminantEigenvalue
import Definitions.hex_43.hex_3e.Def_CompanionTheory_AutomorphicTheory_PieriRules_PieriDegreeBounds_CasimirScalarOfCapelliDeterminantEigenvalueImpor
import Definitions.hex_a2.hex_65.Def_CompanionTheory_AutomorphicTheory_ZuckermanCommutation_ZuckermanFunctors_IsSimpleFam
import Definitions.hex_12.hex_27.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_CasimirDiagonalSum
import Theorems.hex_76.hex_ac.Thm_GlobalTheory_CompanionTheory_CasimirDS_dC_coe

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CompanionTheory.Zuck BranchingSupport Matrix Finset
open scoped InnerProductSpace Kronecker
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CasimirDS
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.ThreeDimData
variable {k r : ℕ}
namespace GlobalTheory.CompanionTheory.CasimirDS
theorem _root_.solution (U : URep k r) : U.R.IsE 1 (fun a b => U.dC (Matrix.single a b 1)) := by
  intro a b v
  rw [dC_coe, inv_one, Matrix.one_mul, Matrix.mul_one]
end GlobalTheory.CompanionTheory.CasimirDS
