-- Prove2me | solution 1 for GlobalTheory.SatNonzero.laurentCoeffs_eq_of_eval_on_complexTorus
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T05:36:13.755479+00:00
-- url     : https://prove2.me/submissions/52dbcaac-08d4-48e9-939c-3141e2d95662

import Mathlib
import Definitions.hex_b8.hex_f2.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_FinIso
import Definitions.hex_fe.hex_34.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RingSpecNormalisedCharacterEq
import Definitions.hex_fc.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RecProdRecSatakeLL
import Definitions.hex_bb.hex_07.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__StandardCosocleGL_b40d423be58a90da
import Definitions.hex_12.hex_74.Def_Formalism_SharpRestriction_LevelLetterCocycles_SphericalInertData
import Definitions.hex_3d.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_UnitarySatakeEqOfSameUnramifiedBaseChange
import Definitions.hex_7a.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_UnitarySatakeTransformIsLaurentPolynomial
import Definitions.hex_c9.hex_96.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_UnitaryIwasawaCellBoundSmallTorusDoubleCoset
import Definitions.hex_5e.hex_06.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsAntiJFrame
import Definitions.hex_75.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SphericalHeckeValuesSameParameters
import Definitions.hex_73.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SatakeParameterNeZeroOfSameTransform
import Theorems.hex_26.hex_b0.Thm_Formalism_DivisionValues_FinitelyNonzeroLinear_Fnl_sum
import Theorems.hex_17.hex_78.Thm_GlobalTheory_InertThetaCompare_mono_injective
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host GlobalTheory.HeightCounting NumberField IsDedekindDomain GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.FormDict GlobalTheory.DefiniteBC
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
noncomputable section
open GlobalTheory GlobalTheory.SatNonzero
variable {m : ℕ}
namespace GlobalTheory.SatNonzero
theorem _root_.solution (s s' : (Fin m → ℤ) →₀ ℂ)
    (h : ∀ x : Fin m → ℂˣ, ev0 (fun i => (x i : ℂ)) s = ev0 (fun i => (x i : ℂ)) s') : s = s' := by
  have li := (linearIndependent_monoidHom (Fin m → ℂˣ) ℂ).comp _
    (GlobalTheory.InertThetaCompare.mono_injective (m := m))
  rw [← sub_eq_zero]
  refine linearIndependent_iff.1 li _ ?_
  funext x
  have hx := h x
  rw [← sub_eq_zero, ← map_sub] at hx
  rw [Pi.zero_apply, ← hx, Finsupp.linearCombination_apply, ev0, Finsupp.linearCombination_apply, Finsupp.sum, Finsupp.sum,
    Finset.sum_apply]
  rfl
end GlobalTheory.SatNonzero
