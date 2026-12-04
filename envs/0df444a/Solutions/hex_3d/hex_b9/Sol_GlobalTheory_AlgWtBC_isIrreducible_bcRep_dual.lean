-- Prove2me | solution 1 for GlobalTheory.AlgWtBC.isIrreducible_bcRep_dual
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T06:27:51.941651+00:00
-- url     : https://prove2.me/submissions/a094c93e-c363-4dc0-9d15-5729a36d94ed

import Mathlib
import Definitions.hex_60.hex_65.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IncludeLInjective
import Definitions.hex_1e.hex_a9.Def_Formalism_LocalToGlobal_IndefiniteReal_DoubleCosetOperators_TwistedCharacterValue
import Definitions.hex_6a.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsotypicFactorOfIsIrreduciblePiFiniteGroups
import Definitions.hex_cf.hex_51.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContragredientIsIrreducibleFiniteDimensionalStatement
import Definitions.hex_d3.hex_62.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_WeightTensorRepOfEmbeddingsIsIrreducibleStatement
import Definitions.hex_37.hex_46.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsIrreducibleBaseChangeWeightTensorDualRepOfEmbe
import Theorems.hex_a3.hex_2e.Thm_GlobalTheory_AlgWtBC_dualBC_natural
import Theorems.hex_f9.hex_6c.Thm_Formalism_L2_NT_IsTeich_injective
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_35.hex_04.Thm_GlobalTheory_PiIsotypic_isIrreducible_of_linearEquiv
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host Formalism.L2.NT Formalism.IndefR.NX GlobalTheory.HeightCounting GlobalTheory.HeightCounting.FormsStep NumberField IsDedekindDomain Polynomial
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.AlgWtBC
variable {K K' : Type} [Field K] [Field K'] [Algebra K K'] {G : Type} [Group G]
  {V : Type} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
namespace GlobalTheory.AlgWtBC
theorem _root_.solution (ρ : Representation K G V)
    (h : (bcRep (K' := K') ρ).dual.IsIrreducible) : (bcRep (K' := K') ρ.dual).IsIrreducible := by
  refine GlobalTheory.PiIsotypic.isIrreducible_of_linearEquiv _ _ (dualBC (K' := K') (V := V)).symm ?_ h
  intro g x
  apply dualBC.injective
  rw [LinearEquiv.apply_symm_apply]
  show dualBC ((ρ g⁻¹).dualMap.baseChange K' _) = ((ρ g⁻¹).baseChange K').dualMap x
  rw [dualBC_natural, LinearEquiv.apply_symm_apply]
end GlobalTheory.AlgWtBC
