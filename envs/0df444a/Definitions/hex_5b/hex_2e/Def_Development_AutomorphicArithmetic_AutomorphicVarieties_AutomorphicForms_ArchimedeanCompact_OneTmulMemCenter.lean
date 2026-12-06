-- Prove2me | Definitions.hex_5b.hex_2e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_ArchimedeanCompact_OneTmulMemCenter
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_ArchimedeanCompact_OneTmulMemCenter
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-05T19:53:12.768067+00:00
-- url     : https://prove2.me/theorems/5b2e7697-9d86-5a02-96d1-02052b829110
-- title:
--   One Tmul Mem Center
-- statement:
--   Definitions and structural lemmas for One Tmul Mem Center, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AutomorphicForms/ArchimedeanCompact/OneTmulMemCenter.lean

import Definitions.hex_c4.hex_af.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_ArchimedeanCompact_GrpEqMemArchCompact
import Definitions.hex_19.hex_25.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_SiegelHeights_MultiCentre
import Definitions.hex_9f.hex_a4.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_WignerHighestWeights_SLApply
import Definitions.hex_af.hex_b2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_WignerHighestWeights_LieDecomp
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_86.hex_7e.Thm_GroundTheory_Automorphic_AutomorphicForm_IsSmoothKZ_uAction
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp
import Theorems.hex_77.hex_01.Thm_UpperTheory_V_Cm_isArchSmooth_of_mem
import Theorems.hex_51.hex_0d.Thm_UpperTheory_V_Cm_mem_Sm_of

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix GlobalTheory.CuspRep GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
open scoped TensorProduct
namespace UpperTheory.V.Cm
attribute [local instance 100] LieRing.ofAssociativeRing
variable (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] (a : ℕ)
theorem sm_eq : Sm E a = archSmooth E a :=
  le_antisymm (fun _ h => isArchSmooth_of_mem h) fun _ h => mem_Sm_of h
def smEq : Sm E a ≃ₗ[ℂ] archSmooth E a := LinearEquiv.ofEq _ _ (sm_eq E a)
def uTC : UEnv E a →ₐ[ℝ] Module.End ℂ (Sm E a) :=
  ((smEq E a).symm.conjAlgEquiv ℝ).toAlgHom.comp uAction
abbrev UC (E : Type) [Field E] [NumberField E] (a : ℕ) : Type := ℂ ⊗[ℝ] UEnv E a
def uC : UC E a →ₐ[ℂ] Module.End ℂ (Sm E a) :=
  Algebra.TensorProduct.lift (Algebra.ofId ℂ _) (uTC E a) fun c x => Algebra.commutes c (uTC E a x)
def ιC : Lie E a →ₗ[ℝ] UC E a :=
  (Algebra.TensorProduct.includeRight : UEnv E a →ₐ[ℝ] UC E a).toLinearMap ∘ₗ
    (UniversalEnvelopingAlgebra.ι ℝ).toLinearMap ∘ₗ (lieEq E a).toLinearMap
variable {E a}
def genC (τ : E →+* ℂ) (i j : Fin a) : UC E a := AlgRepEndIrreducible.eL (ιC E a) τ i j
def capC (τ : E →+* ℂ) (u : ℂ) : UC E a := Formalism.REAL.qdet (genC τ) (u + ((a : ℂ) - 1) / 2)
end UpperTheory.V.Cm


