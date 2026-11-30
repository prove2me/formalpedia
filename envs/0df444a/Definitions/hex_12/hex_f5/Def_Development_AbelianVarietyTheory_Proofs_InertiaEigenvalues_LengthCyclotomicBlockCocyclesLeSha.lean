-- Prove2me | Definitions.hex_12.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LengthCyclotomicBlockCocyclesLeSha
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LengthCyclotomicBlockCocyclesLeSha
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-28T05:18:38.16978+00:00
-- url     : https://prove2.me/theorems/12f5210f-0e99-4770-931a-fd5e038c8480
-- title:
--   Length Cyclotomic Block Cocycles Le Sha
-- statement:
--   Definitions and structural lemmas for Length Cyclotomic Block Cocycles Le Sha, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/LengthCyclotomicBlockCocyclesLeSha.lean

import Mathlib
import Definitions.hex_17.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LenCob
import Definitions.hex_91.hex_95.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ActDEqOfEqOne
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_d0.hex_1b.Thm_ReciprocityTheory_Gal_continuous_toGS

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Module GlobalTheory.Cut
open Formalism.GaloisCohomology Pointwise
namespace GlobalTheory.Cut.ShaBound
section Alg
variable {l : ℕ} [Fact l.Prime] (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  [Algebra ℤ_[l] O] [Module.Finite ℤ_[l] O]
theorem algebraMap_inj : Function.Injective (algebraMap ℤ_[l] O) := by
  by_contra h
  have hk : RingHom.ker (algebraMap ℤ_[l] O) ≠ ⊥ := fun h0 => h ((RingHom.injective_iff_ker_eq_bot _).2 h0)
  have hp : (RingHom.ker (algebraMap ℤ_[l] O)).IsPrime := RingHom.ker_isPrime _
  have hm : ((⊥ : Ideal O).comap (algebraMap ℤ_[l] O)).IsMaximal := hp.isMaximal hk
  have : (⊥ : Ideal O).IsMaximal := Ideal.isMaximal_of_isIntegral_of_isMaximal_comap _ hm
  exact IsDiscreteValuationRing.not_a_field O (IsLocalRing.eq_maximalIdeal this).symm
instance faithful : FaithfulSMul ℤ_[l] O := (faithfulSMul_iff_algebraMap_injective _ _).2 (algebraMap_inj O)
end Alg
section Galois
variable {F Ω : Type} [Field F] [NumberField F] [Field Ω] [Algebra F Ω]
variable [IsAlgClosure F Ω] {l : ℕ} [Fact l.Prime] (Dd : LData F Ω l) (e : ℤ) (A : Places F Ω)
abbrev twG : Representation ℤ_[l] (G F Ω) (QZ l) := (qzTw Dd e).comp (toGS Ω _)
def LocTriv (f : G F Ω → QZ l) : Prop :=
  f ∈ Z1 (twG Dd e) ∧ (∀ v, v ∉ Above F l → ∀ g ∈ Ine (F := F) (A.1 v), f g = 0) ∧
    ∀ v ∈ Above F l, ∃ m, ∀ g ∈ Dec (F := F) (A.1 v), f g = twG Dd e g m - m
variable {Dd e A}
def infl (Dd : LData F Ω l) (e : ℤ) : ↥(Z1 (qzTw Dd e)) →ₗ[ℤ_[l]] (G F Ω → QZ l) :=
  (Z1 (twG Dd e)).subtype.comp (restrictCocycles1 (qzTw Dd e) (toGS Ω _) (continuous_toGS Ω _))
end Galois
section Bridge
variable {l : ℕ} [Fact l.Prime] {E Ω : Type} [Field E] [Field Ω] [Algebra E Ω] {Gw : Subgroup (Ω ≃ₐ[E] Ω)}
  {O : Type} [CommRing O] [IsDomain O] [Algebra ℤ_[l] O] [TopologicalSpace O]
end Bridge
end GlobalTheory.Cut.ShaBound
end


