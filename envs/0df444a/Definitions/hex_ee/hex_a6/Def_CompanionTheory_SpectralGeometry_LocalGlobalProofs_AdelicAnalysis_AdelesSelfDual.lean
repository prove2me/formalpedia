-- Prove2me | Definitions.hex_ee.hex_a6.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_AdelesSelfDual
-- name    : CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_AdelesSelfDual
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-29T01:23:43.96883+00:00
-- url     : https://prove2.me/theorems/eea64148-5d32-5df8-b901-737e47da69c6
-- title:
--   Adeles Self Dual
-- statement:
--   Definitions and structural lemmas for Adeles Self Dual, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/AdelicAnalysis/AdelesSelfDual.lean

import Mathlib
import Definitions.hex_48.hex_97.Def_CompanionTheory_SpectralGeometry_CountingDefinitions_AdelicEulerProducts_CountData
import Definitions.hex_46.hex_a1.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_FiniteAdeleTopologyStatement
import Definitions.hex_99.hex_2a.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_StandardAdelicCharacterStatement
import Definitions.hex_0f.hex_91.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_AdelicHaarMeasureScalingStatement
import Definitions.hex_5b.hex_0f.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_AnnihilatorOfAnnihilatorLeStatement
import Definitions.hex_64.hex_da.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_LocDensHI
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Topology GlobalTheory.CompanionTheory.SW.Core
open scoped ENNReal NNReal MatrixGroups nonZeroDivisors Pointwise
noncomputable section
namespace GlobalTheory.CompanionTheory.SW.Core.SelfDual
section Arith
variable (F : Type) [Field F] [NumberField F]
def dinv : AddSubgroup F := (Submodule.traceDual ℤ ℚ (1 : Submodule (𝓞 F) F)).toAddSubgroup
def oG : AddSubgroup F := (1 : Submodule (𝓞 F) F).toAddSubgroup
variable {F}
end Arith
section Generic
variable {G : Type} [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
end Generic
section Adelic
variable (F : Type) [Field F] [NumberField F]
def ohG : AddSubgroup (A F) where
  carrier := Oh F
  add_mem' := fun ha hb v => add_mem (ha v) (hb v)
  zero_mem' := fun v => zero_mem (v.adicCompletionIntegers F)
  neg_mem' := fun ha v => neg_mem (ha v)
def fr : F →+ A F := (algebraMap F (A F)).toAddMonoidHom
variable {F}
def perpG (ψ : AddChar (A F) ℂ) (L : AddSubgroup (A F)) : AddSubgroup (A F) where
  carrier := perp (fun x y => ψ (x * y)) L
  add_mem' := fun {a b} ha hb x hx => by
    have h1 : ψ (x * a) = 1 := ha x hx
    have h2 : ψ (x * b) = 1 := hb x hx
    show ψ (x * (a + b)) = 1
    rw [mul_add, AddChar.map_add_eq_mul, h1, h2, one_mul]
  zero_mem' := fun x _ => by
    show ψ (x * 0) = 1
    rw [mul_zero, AddChar.map_zero_eq_one]
  neg_mem' := fun {a} ha x hx => by
    have h1 : ψ (x * a) = 1 := ha x hx
    show ψ (x * -a) = 1
    rw [mul_neg, AddChar.map_neg_eq_inv, h1, inv_one]
abbrev MG (ψ : AddChar (A F) ℂ) : AddSubgroup (A F) := perpG ψ (ohG F)
variable {ψ : AddChar (A F) ℂ}
def sc (c : F) (hc : c ≠ 0) : A F ≃ₜ A F where
  toFun x := algebraMap F (A F) c * x
  invFun x := algebraMap F (A F) c⁻¹ * x
  left_inv x := by
    show algebraMap F (A F) c⁻¹ * (algebraMap F (A F) c * x) = x
    rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hc, map_one, one_mul]
  right_inv x := by
    show algebraMap F (A F) c * (algebraMap F (A F) c⁻¹ * x) = x
    rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ hc, map_one, one_mul]
  continuous_toFun := continuous_const.mul continuous_id
  continuous_invFun := continuous_const.mul continuous_id
def lat (c : F) : AddSubgroup (A F) := (ohG F).map (AddMonoidHom.mulLeft (algebraMap F (A F) c))
variable [MeasurableSpace (A F)] [BorelSpace (A F)]
end Adelic
end GlobalTheory.CompanionTheory.SW.Core.SelfDual


