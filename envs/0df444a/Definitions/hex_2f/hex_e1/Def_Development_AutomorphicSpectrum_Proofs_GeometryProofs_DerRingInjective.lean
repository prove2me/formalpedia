-- Prove2me | Definitions.hex_2f.hex_e1.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_DerRingInjective
-- name    : Development_AutomorphicSpectrum_Proofs_GeometryProofs_DerRingInjective
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-29T09:09:14.602082+00:00
-- url     : https://prove2.me/theorems/2fe15cb1-5254-5c51-bf46-c5c2eabb062a
-- title:
--   Der Ring Injective
-- statement:
--   Definitions and structural lemmas for Der Ring Injective, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/DerRingInjective.lean

import Mathlib
import Definitions.hex_cc.hex_39.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_TranslateMemIndOrder
import Definitions.hex_38.hex_4e.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ExistsUnitFormLocalizationEtaleNbhd
import Definitions.hex_cc.hex_7f.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_HasValues
import Definitions.hex_2b.hex_9b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsLieModel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.CompanionTheory.Ar.BT.Tan
open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.LieEx
section Alg
variable {R B : Type} [CommRing R] [CommRing B] [Algebra R B] (ε : B →ₐ[R] R)
def augPart (f : B) : RingHom.ker ε :=
  ⟨f - algebraMap R B (ε f), by simp [RingHom.mem_ker]⟩
theorem augPart_coe (f : B) : ((augPart ε f : RingHom.ker ε) : B) = f - algebraMap R B (ε f) := rfl
theorem augPart_add (f g : B) : augPart ε (f + g) = augPart ε f + augPart ε g := by
  apply Subtype.ext
  simp only [Submodule.coe_add, augPart_coe, map_add]
  abel
theorem augPart_smul (r : R) (f : B) : (RingHom.ker ε).toCotangent (augPart ε (r • f)) =
    r • (RingHom.ker ε).toCotangent (augPart ε f) := by
  have h : augPart ε (r • f) = algebraMap R B r • augPart ε f := by
    apply Subtype.ext
    have hr : algebraMap R R r = r := rfl
    simp only [Submodule.coe_smul, augPart_coe, smul_eq_mul, Algebra.smul_def, map_mul,
      AlgHom.commutes, hr]
    ring
  rw [h, map_smul, algebraMap_smul]
theorem augPart_mul (f g : B) : (RingHom.ker ε).toCotangent (augPart ε (f * g)) =
    (ε f) • (RingHom.ker ε).toCotangent (augPart ε g) + (ε g) • (RingHom.ker ε).toCotangent (augPart ε f) := by
  have hab : ((augPart ε f : B) * (augPart ε g : B)) ∈ RingHom.ker ε :=
    Ideal.mul_mem_left _ _ (augPart ε g).2
  have hdec : augPart ε (f * g) =
      ⟨(augPart ε f : B) * (augPart ε g : B), hab⟩ + algebraMap R B (ε f) • augPart ε g +
        algebraMap R B (ε g) • augPart ε f := by
    apply Subtype.ext
    simp only [Submodule.coe_add, Submodule.coe_smul, augPart_coe, smul_eq_mul, map_mul]
    ring
  have h0 : (RingHom.ker ε).toCotangent ⟨(augPart ε f : B) * (augPart ε g : B), hab⟩ = 0 := by
    rw [Ideal.toCotangent_eq_zero, pow_two]
    exact Ideal.mul_mem_mul (augPart ε f).2 (augPart ε g).2
  rw [hdec, map_add, map_add, h0, zero_add, map_smul, map_smul, algebraMap_smul, algebraMap_smul]
variable {V : Type} [AddCommGroup V] [Module R V] [Module Rᵐᵒᵖ V] [IsCentralScalar R V]
def derRing (ψ : (RingHom.ker ε).Cotangent →ₗ[R] V) : B →ₐ[R] TrivSqZeroExt R V :=
  AlgHom.ofLinearMap
    { toFun := fun f => TrivSqZeroExt.inl (ε f) + TrivSqZeroExt.inr (ψ ((RingHom.ker ε).toCotangent (augPart ε f)))
      map_add' := fun f g => by
        rw [augPart_add, map_add, map_add, map_add]
        ext <;> simp <;> abel
      map_smul' := fun r f => by
        rw [augPart_smul, map_smul]
        ext <;> simp }
    (by
      have : augPart ε (1 : B) = 0 := by
        apply Subtype.ext
        simp [augPart_coe]
      simp [this])
    (fun f g => by
      simp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [augPart_mul, map_add, map_smul, map_smul]
      ext <;> simp [add_comm])
end Alg
section Op
variable (R : Type) [CommRing R] (V : Type) [AddCommGroup V] [Module R V]
abbrev opMod : Module Rᵐᵒᵖ V := Module.compHom V ((RingHom.id R).fromOpposite fun _ _ => mul_comm _ _)
end Op
section Red
variable {R : Type} [CommRing R] (I : Ideal R)
def kap : TrivSqZeroExt R (R ⧸ I) →ₐ[R] DualNumber (R ⧸ I) where
  toFun a := TrivSqZeroExt.inl (Ideal.Quotient.mk I a.fst) + TrivSqZeroExt.inr a.snd
  map_one' := by refine TrivSqZeroExt.ext ?_ ?_ <;> simp
  map_zero' := by refine TrivSqZeroExt.ext ?_ ?_ <;> simp
  map_add' a b := by refine TrivSqZeroExt.ext ?_ ?_ <;> simp
  map_mul' a b := by
    refine TrivSqZeroExt.ext ?_ ?_
    · simp
    · simp [TrivSqZeroExt.snd_mul, Algebra.smul_def, mul_comm, TrivSqZeroExt.algebraMap_eq_inl]
  commutes' r := by
    refine TrivSqZeroExt.ext ?_ ?_ <;> simp [TrivSqZeroExt.algebraMap_eq_inl']
end Red
section Rel
variable {R : Type} [CommRing R] [IsDomain R] {T : Type} [CommGroup T]
  {V : Type} [AddCommGroup V] [Module R V] [Module Rᵐᵒᵖ V] [IsCentralScalar R V]
abbrev ev1 (Γ : QFGroup R T) : Γ.btOrder ⊤ →ₐ[R] R := evalAt (Γ.btOrder ⊤) 1
def TanRel (Γ : QFGroup R T) {S : Scheme.{0}} {G : Over S} {x : Spec (CommRingCat.of R) ⟶ S} (i : Γ.G.left ⟶ G.left)
    (j : Γ.G.left ⟶ Spec (CommRingCat.of (Γ.btOrder ⊤))) (ψ : omega (Γ.btOrder ⊤) →ₗ[R] V) (v : ob x V ⟶ G) : Prop :=
  ∃ y : Spec (CommRingCat.of (TrivSqZeroExt R V)) ⟶ Γ.G.left,
    y ≫ Γ.G.hom = Spec.map (CommRingCat.ofHom (algebraMap R (TrivSqZeroExt R V))) ∧
    y ≫ j = Spec.map (CommRingCat.ofHom (derRing (ev1 Γ) ψ).toRingHom) ∧
    y ≫ i = v.left
end Rel
end GlobalTheory.CompanionTheory.Ar.BT.Tan


