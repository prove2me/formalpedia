-- Prove2me | solution 1 for GlobalTheory.CocycleSplit.exists_twisted_algebra
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T10:38:00.881464+00:00
-- url     : https://prove2.me/submissions/6768f8de-bf44-40df-b46c-f3e14a29b4de

import Mathlib
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaUnifAV
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_bd.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_KerScheme
import Definitions.hex_72.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_EtaleOfTwistedBasis

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.CocycleSplit
namespace GlobalTheory.CocycleSplit
theorem _root_.solution (R : Type) [CommRing R] (C : Type) [CommGroup C] (c : C → C → Rˣ)
    (hs : ∀ x y, c x y = c y x) (hc : ∀ x y z, c x y * c (x * y) z = c y z * c x (y * z)) :
    ∃ (A : Type) (_ : CommRing A) (_ : Algebra R A) (e : Module.Basis C R A),
      (∀ x y, e x * e y = (c x y : R) • e (x * y)) ∧ e 1 = algebraMap R A (c 1 1) := by
  classical
  set T : C → Module.End R (C →₀ R) := fun x =>
    Finsupp.linearCombination R (fun y => Finsupp.single (x * y) (c x y : R)) with hTeq
  have hTs : ∀ x y (r : R), T x (Finsupp.single y r) = Finsupp.single (x * y) (r * c x y) := by
    intro x y r
    simp [hTeq, Finsupp.linearCombination_single, Finsupp.smul_single]
  have hcR : ∀ x y z, (c x y : R) * c (x * y) z = c y z * c x (y * z) := by
    intro x y z
    have := congrArg (fun t : Rˣ => (t : R)) (hc x y z)
    simpa using this
  have hc1 : ∀ z, c 1 z = c 1 1 := by
    intro z
    have h := hc 1 1 z
    simp only [one_mul] at h
    exact (mul_right_cancel h).symm
  have hT1 : T 1 = (c 1 1 : R) • 1 := by
    apply Finsupp.lhom_ext
    intro z r
    rw [hTs, LinearMap.smul_apply, Module.End.one_apply, Finsupp.smul_single, hc1, one_mul,
      smul_eq_mul, mul_comm]
  have hTmul : ∀ x y, T x * T y = (c x y : R) • T (x * y) := by
    intro x y
    apply Finsupp.lhom_ext
    intro z r
    rw [Module.End.mul_apply, hTs, hTs, LinearMap.smul_apply, hTs, Finsupp.smul_single, mul_assoc,
      smul_eq_mul, mul_assoc x y z]
    congr 1
    linear_combination (-r) * hcR x y z
  have hcomm : ∀ a ∈ Set.range T, ∀ b ∈ Set.range T, a * b = b * a := by
    rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
    rw [hTmul, hTmul, hs, mul_comm x y]
  have hAc := Algebra.isMulCommutative_adjoin R hcomm
  set S := Algebra.adjoin R (Set.range T) with hSeq
  let hA : CommRing S :=
    { (inferInstance : Ring S) with mul_comm := fun a b => hAc.is_comm.comm a b }
  let f : R →+* S :=
    { toFun := fun r => ⟨algebraMap R (Module.End R (C →₀ R)) r, S.algebraMap_mem r⟩
      map_one' := Subtype.ext (map_one _)
      map_mul' := fun r s => Subtype.ext (map_mul _ r s)
      map_zero' := Subtype.ext (map_zero _)
      map_add' := fun r s => Subtype.ext (map_add _ r s) }
  let alg : Algebra R S := f.toAlgebra
  let V : S →ₗ[R] Module.End R (C →₀ R) :=
    { toFun := fun a => (a : Module.End R (C →₀ R))
      map_add' := fun _ _ => rfl
      map_smul' := fun r a => by
        show algebraMap R _ r * (a : Module.End R (C →₀ R)) = r • (a : Module.End R (C →₀ R))
        rw [Algebra.smul_def] }
  let e : C → S := fun x => ⟨T x, Algebra.subset_adjoin ⟨x, rfl⟩⟩
  have hliT : LinearIndependent R T := by
    have h0 := (Finsupp.basisSingleOne : Module.Basis C R (C →₀ R)).linearIndependent.units_smul
      (fun x => c x 1)
    apply LinearIndependent.of_comp (LinearMap.applyₗ (Finsupp.single (1 : C) (1 : R)))
    convert h0 using 1
    funext x
    simp [hTs, Units.smul_def, Finsupp.smul_single]
  have hli : LinearIndependent R e := LinearIndependent.of_comp V hliT
  have hone : (1 : Module.End R (C →₀ R)) = ((c 1 1)⁻¹ : Rˣ) • T 1 := by
    rw [hT1, Units.smul_def, smul_smul, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul]
  have hle : Algebra.adjoin R (Set.range T) ≤ (Submodule.span R (Set.range T)).toSubalgebra
      (by rw [hone]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))
      (by
        intro a b ha hb
        have hm := Submodule.mul_mem_mul ha hb
        rw [Submodule.span_mul_span] at hm
        refine Submodule.span_le.2 ?_ hm
        rintro _ ⟨_, ⟨x, rfl⟩, _, ⟨y, rfl⟩, rfl⟩
        beta_reduce
        rw [hTmul]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)) :=
    Algebra.adjoin_le (fun _ h => Submodule.subset_span h)
  have hsp : ⊤ ≤ Submodule.span R (Set.range e) := by
    intro y _
    have hy : (y : Module.End R (C →₀ R)) ∈ Submodule.span R (Set.range T) := hle y.2
    have hr : Set.range T = V '' Set.range e := by
      rw [← Set.range_comp]
      rfl
    rw [hr, ← Submodule.map_span] at hy
    obtain ⟨z, hz, hzy⟩ := hy
    have hzy' : z = y := Subtype.ext hzy
    exact hzy' ▸ hz
  refine ⟨S, hA, alg, Module.Basis.mk hli hsp, fun x y => ?_, ?_⟩
  · rw [Module.Basis.mk_apply, Module.Basis.mk_apply, Module.Basis.mk_apply]
    apply Subtype.ext
    show T x * T y = algebraMap R (Module.End R (C →₀ R)) (c x y : R) * T (x * y)
    rw [hTmul, Algebra.smul_def]
  · rw [Module.Basis.mk_apply]
    apply Subtype.ext
    show T 1 = algebraMap R (Module.End R (C →₀ R)) (c 1 1 : R)
    rw [hT1, Algebra.algebraMap_eq_smul_one]
end GlobalTheory.CocycleSplit
