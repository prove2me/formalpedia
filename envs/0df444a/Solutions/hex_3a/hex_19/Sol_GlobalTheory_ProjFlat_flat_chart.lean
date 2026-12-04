-- Prove2me | solution 1 for GlobalTheory.ProjFlat.flat_chart
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T22:28:05.489842+00:00
-- url     : https://prove2.me/submissions/1e512cc5-8aac-49ae-b477-970d0d92b18f

import Mathlib
import Definitions.hex_f5.hex_19.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_FiniteHomogeneousInf
import Definitions.hex_e4.hex_05.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_ExistsTwoPoints
import Definitions.hex_23.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverCompOfIsClosedImmersion
import Definitions.hex_29.hex_56.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_IsHomogeneousXPowMulAddXPowMul
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_76.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsProjCoordRepresentationHomogeneousIdealFla
import Theorems.hex_25.hex_37.Thm_GlobalTheory_Cartier_IsRegularFn_mul
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_5b.hex_0c.Thm_GlobalTheory_ProjSpace_ptEquiv_mk
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.Descent.freeIso_hom
attribute [local simp] GlobalTheory.ProjSpace.gradedMap_apply
attribute [local simp] GlobalTheory.ProjSpace.ptEquiv_mk
attribute [local simp] GlobalTheory.QCoh.Qcqs.appLinearBase_apply
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
open GlobalTheory.ZM
noncomputable section
open GlobalTheory GlobalTheory.ProjFlat
open MvPolynomial TopologicalSpace GlobalTheory.ProjSpace GlobalTheory.ProjQuot GlobalTheory.QCoh.Qcqs
variable {R A σ : Type} [CommRing R] [CommRing A] [Algebra R A] {r : σ → A} {i : σ}
  {I : Ideal (MvPolynomial σ R)}
namespace GlobalTheory.ProjFlat
theorem _root_.solution (hi : r i = 1) (hr : Function.Surjective (aeval (R := R) r))
    (H : ∀ t (F : MvPolynomial σ R), F.IsHomogeneous t → (aeval r F = 0 ↔ ∃ k, X i ^ k * F ∈ I)) (d : ℕ)
    (hfl : ∀ e ≥ d, Module.Flat R (↥(homogeneousSubmodule σ R e) ⧸
      (I.restrictScalars R).comap (homogeneousSubmodule σ R e).subtype)) : Module.Flat R A := by
  refine Module.Flat.of_forall_isTrivialRelation fun {l f x} h => ?_
  have h0 : ∀ a, ∃ (n : ℕ) (G : MvPolynomial σ R), G.IsHomogeneous n ∧ aeval r G = x a := fun a => by
    obtain ⟨p, hp⟩ := hr (x a)
    rw [← hp]
    exact exists_isHomogeneous_aeval_eq hi p
  choose n G hG eG using h0
  let m := Finset.univ.sup n
  have hG' : ∀ a, (X i ^ (m - n a) * G a).IsHomogeneous m := fun a => by
    have := (isHomogeneous_X_pow (R := R) i (m - n a)).mul (hG a)
    rwa [Nat.sub_add_cancel (Finset.le_sup (f := n) (Finset.mem_univ a))] at this
  have hS : (∑ a, f a • (X i ^ (m - n a) * G a)).IsHomogeneous m :=
    (homogeneousSubmodule σ R m).sum_mem fun a _ => (homogeneousSubmodule σ R m).smul_mem _ (hG' a)
  obtain ⟨k, hk⟩ := (H m _ hS).1 (by simp only [map_sum, map_smul, aeval_X_pow_mul hi, eG, h])
  have := hfl (d + k + m) (by omega)
  let N := (I.restrictScalars R).comap (homogeneousSubmodule σ R (d + k + m)).subtype
  let y : Fin l → homogeneousSubmodule σ R (d + k + m) := fun a =>
    ⟨X i ^ (d + k) * (X i ^ (m - n a) * G a), (isHomogeneous_X_pow i _).mul (hG' a)⟩
  have hy : ∑ a, f a • N.mkQ (y a) = 0 := by
    simp only [← map_smul, ← map_sum]
    refine (Submodule.Quotient.mk_eq_zero _).2 ?_
    change (homogeneousSubmodule σ R (d + k + m)).subtype _ ∈ I
    have e : (homogeneousSubmodule σ R (d + k + m)).subtype (∑ a, f a • y a) =
        X i ^ d * (X i ^ k * ∑ a, f a • (X i ^ (m - n a) * G a)) := by
      simp only [map_sum, map_smul, Finset.mul_sum, mul_smul_comm, y, Submodule.subtype_apply, pow_add,
        _root_.mul_assoc]
    rw [e]
    exact I.mul_mem_left _ hk
  let θ : (homogeneousSubmodule σ R (d + k + m) ⧸ N) →ₗ[R] A :=
    N.liftQ ((aeval r).toLinearMap ∘ₗ (homogeneousSubmodule σ R (d + k + m)).subtype) fun F hF =>
      (H _ F.1 F.2).2 ⟨0, by rw [pow_zero, _root_.one_mul]; exact hF⟩
  have hθ : ∀ a, θ (N.mkQ (y a)) = x a := fun a => by
    change aeval r (X i ^ (d + k) * (X i ^ (m - n a) * G a)) = _
    rw [aeval_X_pow_mul hi, aeval_X_pow_mul hi, eG]
  obtain ⟨s, c, z, hz, hc⟩ := Module.Flat.isTrivialRelation_of_sum_smul_eq_zero hy
  refine ⟨s, c, fun j => θ (z j), fun a => ?_, hc⟩
  rw [← hθ, show N.mkQ (y a) = _ from hz a, map_sum]
  simp only [map_smul]
end GlobalTheory.ProjFlat
