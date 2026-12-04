-- Prove2me | Definitions.hex_02.hex_e6.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_LocalGlobalCompatibility_TemperedLocalGlobal_WeilGroupRestriction_CyclicCMExtension
-- name    : Development_WeilBound_CoreStatements_AutomorphicKernels_LocalGlobalCompatibility_TemperedLocalGlobal_WeilGroupRestriction_CyclicCMExtension
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-04T10:42:05.477488+00:00
-- url     : https://prove2.me/theorems/02e672a5-835d-527d-b052-2ac383420e09
-- title:
--   Cyclic CMExtension
-- statement:
--   Definitions and structural lemmas for Cyclic CMExtension, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/LocalGlobalCompatibility/TemperedLocalGlobal/WeilGroupRestriction/CyclicCMExtension.lean

import Mathlib
import Definitions.hex_1a.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ChebotarevDegreeOneStatement
import Definitions.hex_6e.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WeilGroupAtPlaceDenseInDecompositionGroupStatement
import Definitions.hex_ce.hex_be.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_LocalGlobalCompatibility_TemperedLocalGlobal_WeilGroupRestriction_IwahoriCompatibilityOfChains
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial
open GlobalTheory GlobalTheory.GalOfCusp GlobalTheory.CuspRep GlobalTheory.WeilDeligne GlobalTheory.LocLanglands GlobalTheory.LocGL GlobalTheory.Pst GlobalTheory.UnitaryBC GlobalTheory.HeckeGal Neutral.B1 Formalism.L2.Host Formalism.MainNotions.N
open PositivityTheory.Pf1.CLGD.DescRes
open scoped Pointwise
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
namespace PositivityTheory.Pf1.CLGD.K.CyclicCMExtension
open ComplexConjugate
section Restrict
variable (F : Type*) {E Ω : Type*} [Field F] [Field E] [Field Ω] [Algebra F E] [Algebra E Ω] [Algebra F Ω]
  [IsScalarTower F E Ω]
abbrev res : (Ω ≃ₐ[E] Ω) →* (Ω ≃ₐ[F] Ω) := AlgEquiv.restrictScalarsHom F
def liftE (τ : Ω ≃ₐ[F] Ω) (h : ∀ e : E, τ (algebraMap E Ω e) = algebraMap E Ω e) : Ω ≃ₐ[E] Ω :=
  { τ.toRingEquiv with commutes' := h }
end Restrict
section Descend
variable (F : Type*) {E Ω : Type*} [Field F] [Field E] [Field Ω] [Algebra F E] [Algebra E Ω] [Algebra F Ω]
  [IsScalarTower F E Ω]
end Descend
section Descend2
variable (F : Type*) {E Ω : Type*} [Field F] [Field E] [Field Ω] [Algebra F E] [Algebra E Ω] [Algebra F Ω]
  [IsScalarTower F E Ω]
end Descend2
section Conj
open ComplexConjugate Polynomial
end Conj
section CM
open ComplexConjugate
end CM
section Split
variable {F E Ω : Type*} [Field F] [Field E] [Field Ω] [Algebra F E] [Algebra E Ω] [Algebra F Ω] [IsScalarTower F E Ω]
end Split
section Places
end Places
end PositivityTheory.Pf1.CLGD.K.CyclicCMExtension
namespace PositivityTheory.Pf1.CLGD.K.CyclicCMExtension.Loc
section Deg
variable {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω]
variable [IsAlgClosure E Ω]
end Deg
section Main
variable {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω]
end Main
end PositivityTheory.Pf1.CLGD.K.CyclicCMExtension.Loc
namespace PositivityTheory.Pf1.CLGD.K.CyclicCMExtension
open ComplexConjugate
section Local
variable {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω]
end Local
section SlopeTestRemainingChoices
end SlopeTestRemainingChoices
end PositivityTheory.Pf1.CLGD.K.CyclicCMExtension
namespace PositivityTheory.Pf1.CLGD.K
end PositivityTheory.Pf1.CLGD.K


