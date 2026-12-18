-- Prove2me | solution 1 for GlobalTheory.CDimAlg.trdeg_lt_aleph0_of_essFiniteType
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-18T00:33:30.923486+00:00
-- url     : https://prove2.me/submissions/27b266a2-a2b1-4f1e-bea0-0a2078921d8b

import Definitions.hex_5a.hex_3f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasRigidCoords
import Definitions.hex_5a.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothOfRelativeDimensionOfIsEtaleCompletion
import Definitions.hex_7f.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RingKrullDimAddEqOfTrBasis
import Definitions.hex_fb.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RingKrullDimAddTrdegCompletionPolynomial
import Theorems.hex_c7.hex_ee.Thm_Formalism_L2_DIV_CoF_val_injective
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.UChart GlobalTheory.UCanon
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.CDimAlg
namespace GlobalTheory.CDimAlg
theorem _root_.solution (F W : Type) [Field F] [CommRing W] [IsDomain W] [Algebra F W]
    [Algebra.EssFiniteType F W] : Algebra.trdeg F W < Cardinal.aleph0 := by
  set W₀ := Algebra.EssFiniteType.subalgebra F W
  haveI : FaithfulSMul W₀ W := (faithfulSMul_iff_algebraMap_injective _ _).2 Subtype.val_injective
  haveI : Algebra.IsAlgebraic W₀ W := IsLocalization.isAlgebraic W (Algebra.EssFiniteType.submonoid F W)
  have h := trdeg_add_eq F W₀ (A := W)
  rw [trdeg_eq_zero (R := W₀) (A := W), add_zero] at h
  rw [← h]
  exact trdeg_lt_aleph0_of_finiteType
end GlobalTheory.CDimAlg
