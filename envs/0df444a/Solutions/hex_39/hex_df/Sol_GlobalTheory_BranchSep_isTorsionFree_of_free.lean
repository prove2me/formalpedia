-- Prove2me | solution 1 for GlobalTheory.BranchSep.isTorsionFree_of_free
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-18T00:16:53.62433+00:00
-- url     : https://prove2.me/submissions/c9c47c0f-ee28-4bf4-9f0b-1d4ab489e723

import Mathlib
import Definitions.hex_dc.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FromBaseAlt
import Definitions.hex_e5.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BoundaryFormNonlocalDvr
import Definitions.hex_43.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FinitelyManyIsoClassesProjectiveNumberField
import Definitions.hex_1e.hex_24.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ConeAtOfToricChart
import Definitions.hex_cb.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PolynomialSupportHolds
import Definitions.hex_56.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_LinearUniformisationTorsionIsomorphism
import Definitions.hex_cd.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCommonSemiAbelianPullbackTwoUnitaryTraits
import Definitions.hex_84.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProdClassGroupMk0EqOfLinearEquivPiStatement
import Definitions.hex_f8.hex_91.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SteinitzPiIdealsLinearEquivOfClassGroupProdStatement
import Definitions.hex_97.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLocalHomCompleteDVRPrincipalMaximalIdealStatement
import Definitions.hex_b7.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLocalPushoutUnramifiedCharZeroStatement
import Definitions.hex_cc.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BoundaryBranchesDistinctPrimesToricChart
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_43.hex_5d.Thm_Formalism_FrobeniusOrbits_Inertia_algebraMap_smul
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped nonZeroDivisors
noncomputable section
open IsLocalRing ReciprocityTheory.AnForm.R GlobalTheory.Toroidal
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R
open GlobalTheory GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.UChart
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.BranchSep
namespace GlobalTheory.BranchSep
theorem _root_.solution (E : Type) [Field E] [NumberField E] (X : Type) [AddCommGroup X] [Module (𝓞 E) X]
    [Module.Free ℤ X] : Module.IsTorsionFree (𝓞 E) X := by
  refine Module.IsTorsionFree.of_smul_eq_zero fun c x h => ?_
  by_contra hcx
  push_neg at hcx
  obtain ⟨r, hr, α, hα⟩ := (Algebra.IsAlgebraic.isAlgebraic (R := ℤ) c).exists_nonzero_dvd
    (mem_nonZeroDivisors_of_ne_zero hcx.1)
  have : r • x = 0 := by
    rw [← algebraMap_smul (𝓞 E) r x, hα, mul_comm, mul_smul, h, smul_zero]
  exact hcx.2 ((smul_eq_zero.1 this).resolve_left hr)
end GlobalTheory.BranchSep
