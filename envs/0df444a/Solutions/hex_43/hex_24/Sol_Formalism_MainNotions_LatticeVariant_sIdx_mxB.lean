-- Prove2me | solution 1 for Formalism.MainNotions.LatticeVariant.sIdx_mxB
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T12:12:48.341889+00:00
-- url     : https://prove2.me/submissions/a848ac8d-8e4f-4a5a-9059-4c607ac49690

import Mathlib
import Definitions.hex_09.hex_51.Def_Formalism_SharpRestriction_LevelLetterCocycles_LatticeVariant
import Definitions.hex_65.hex_9b.Def_Formalism_SharpRestriction_LevelLetterCocycles_CurveIdealTorusProperties
import Definitions.hex_22.hex_1a.Def_Formalism_SharpRestriction_LevelLetterCocycles_CommutingEndomorphismPreservesInvariants
import Definitions.hex_9f.hex_2d.Def_Formalism_PadicSubsetSums_StableGradedCounts_TWReuse
import Definitions.hex_38.hex_16.Def_Formalism_PadicSubsetSums_StableGradedCounts_TWHeckeDetFactors
import Definitions.hex_c8.hex_33.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_CayleySignature
import Definitions.hex_49.hex_c0.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_CommonEigenvectorBis
import Definitions.hex_1a.hex_02.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_NormLeOneOfMonicRoot
import Definitions.hex_8c.hex_86.Def_Formalism_SharpRestriction_LevelLetterCocycles_LinearIndependentSmulOfNeZero
import Theorems.hex_3d.hex_8d.Thm_Formalism_MainNotions_LatticeVariant_sIdx_vecOf
import Theorems.hex_12.hex_71.Thm_Formalism_MainNotions_LatticeVariant_eq_vecOf_mxB
import Theorems.hex_1a.hex_a8.Thm_Formalism_MainNotions_LatticeVariant_span_basis_eq
import Theorems.hex_d8.hex_26.Thm_Formalism_MainNotions_LatticeVariant_linearIndependent_basis_coe
import Theorems.hex_b2.hex_d7.Thm_Formalism_MainNotions_LatticeVariant_det_mxB_ne_zero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.LatticeVariant
open Formalism.IrreducibleCountingLemmas.TW
open scoped TensorProduct
open Formalism.MainNotions.IntegralHeckeForms (IsLatIn)
open Formalism.MainNotions.BlochKatoReduction.Gen (nval)
variable {O Fm : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [AddCommGroup Fm] [Module O Fm]
  {B : Submodule O Fm} {d : ℕ} (β : Module.Basis (Fin d) O B)
namespace Formalism.MainNotions.LatticeVariant
theorem _root_.solution (l : ℕ) (x : Fin d → Fm) (hx : ∀ a, x a ∈ B) (hli : LinearIndependent O x) :
    Formalism.MainNotions.IntegralHeckeForms.sIdx l B (Submodule.span O (Set.range x)) = nval O l (mxB β x hx).det := by
  have h := sIdx_vecOf l (linearIndependent_basis_coe β) (det_mxB_ne_zero β x hx hli)
  rw [← eq_vecOf_mxB β x hx, span_basis_eq β] at h
  exact h
end Formalism.MainNotions.LatticeVariant
