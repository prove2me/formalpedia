-- Prove2me | Definitions.hex_2a.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleDescentPicardGroup
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleDescentPicardGroup
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-03T01:25:26.856491+00:00
-- url     : https://prove2.me/theorems/2a2bad17-5c57-556a-9124-3164326bd62f
-- title:
--   Etale Descent Picard Group
-- statement:
--   Definitions and structural lemmas for Etale Descent Picard Group, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EtaleDescentPicardGroup.lean

import Mathlib
import Definitions.hex_70.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IndEtOfForallFinset
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_55.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PositiveDegreeClassesDieOnEtaleCoverStatement
import Definitions.hex_3c.hex_74.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsEtaleFaithfullyFlatRefiningEtaleSurjectionStatement
import Definitions.hex_17.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleCocycleCoboundaryIffStatement
import Definitions.hex_6a.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BijectiveMultiplicativeGroupSectionsUnitsStatement
import Definitions.hex_ae.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PicFaithfullyFlatDescentUnitCocyclesStatement
import Definitions.hex_f2.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsEtaleFaithfullyFlatPicMapAlgebraEqOneStatement
import Theorems.hex_26.hex_45.Thm_GlobalTheory_EtC_FreeHom_ext
import Theorems.hex_d5.hex_39.Thm_GlobalTheory_T_bijective_multiplicativeGroup_sections_units
import Theorems.hex_32.hex_73.Thm_GlobalTheory_T_etale_cocycle_coboundary_iff
import Theorems.hex_0b.hex_a4.Thm_GlobalTheory_T_pic_faithfullyFlat_descent_unitCocycles
import Theorems.hex_cd.hex_83.Thm_GroundTheory_GroupCoh_cupCochainsTensor_tmul
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_17.hex_c3.Thm_GroundTheory_ProfCoh_nestedLinearEquiv_apply
import Theorems.hex_9d.hex_3e.Thm_P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
import Theorems.hex_2f.hex_46.Thm_P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.GroupCoh.cupCochainsTensor_tmul
attribute [local simp] GroundTheory.ProfCoh.isDiscreteRep_apply
attribute [local simp] GroundTheory.ProfCoh.mem_stabilizer
attribute [local simp] GroundTheory.ProfCoh.nestedLinearEquiv_apply
attribute [local simp] P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
attribute [local simp] P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6


set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex Simplicial TensorProduct GlobalTheory.EtC
noncomputable section
namespace GlobalTheory.EtC.PicardFirstCohomology
def gsi (C : CommRingCat.{0}) : Γ(Spec C, ⊤) ≃+* C := (Scheme.ΓSpecIso C).commRingCatIsoToRingEquiv
def gmOf (C : CommRingCat.{0}) : Additive Cˣ →+ (onRings Gm).obj C :=
  ((toSheafify Scheme.etaleTopology (Scheme.Γ ⋙ unitsF)).app (op (Spec C))).hom.toAddMonoidHom.comp
    ((AddEquiv.ulift.{0, 1}.symm : Additive Γ(Spec C, ⊤)ˣ ≃+ ULift.{1} (Additive Γ(Spec C, ⊤)ˣ)).toAddMonoidHom.comp
      (MulEquiv.toAdditive (Units.mapEquiv (gsi C).symm.toMulEquiv)).toAddMonoidHom)
theorem gmOf_bijective (C : CommRingCat.{0}) : Function.Bijective (gmOf C) := by
  have h := GlobalTheory.T.bijective_multiplicativeGroup_sections_units (Spec C)
  have h2 : Function.Bijective (fun a : Additive Cˣ =>
      (ULift.up (Additive.ofMul (Units.mapEquiv (gsi C).symm.toMulEquiv a.toMul)) : ULift.{1} (Additive Γ(Spec C, ⊤)ˣ))) :=
    ((MulEquiv.toAdditive (Units.mapEquiv (gsi C).symm.toMulEquiv)).toEquiv.trans Equiv.ulift.symm).bijective
  exact h.comp h2
theorem gmOf_nat {C D : CommRingCat.{0}} (f : C ⟶ D) (a : Additive Cˣ) :
    ((onRings Gm).map f).hom (gmOf C a) = gmOf D (MonoidHom.toAdditive (Units.map f.hom.toMonoidHom) a) := by
  have h := congrArg (fun φ => φ.hom (ULift.up (Additive.ofMul (Units.mapEquiv (gsi C).symm.toMulEquiv a.toMul)) :
      ULift.{1} (Additive Γ(Spec C, ⊤)ˣ)))
    ((toSheafify Scheme.etaleTopology (Scheme.Γ ⋙ unitsF)).naturality (Spec.map f).op)
  simp only [ModuleCat.hom_comp] at h
  refine h.symm.trans ?_
  refine congrArg (fun y => ((toSheafify Scheme.etaleTopology (Scheme.Γ ⋙ unitsF)).app (op (Spec D))).hom y) ?_
  apply ULift.ext
  apply Units.ext
  have := congrArg (fun φ => φ.hom ((a.toMul : Cˣ) : C)) (Scheme.ΓSpecIso_inv_naturality f)
  simp only [CommRingCat.hom_comp, RingHom.comp_apply] at this
  exact this.symm
variable {A B : Type} [CommRing A] [CommRing B] [Algebra A B]
theorem mem_cocycles_units_iff (w : (B ⊗[A] B)ˣ) :
    gmOf (CommRingCat.of (B ⊗[A] B)) (Additive.ofMul w) ∈ Z1 Gm A B ↔ UCoc A B w := by
  unfold Z1 UCoc
  change (_ = _) ↔ _
  rw [AddMonoidHom.add_apply]
  erw [gmOf_nat, gmOf_nat, gmOf_nat]
  rw [← map_add, (gmOf_bijective _).1.eq_iff]
  simp only [MonoidHom.toAdditive_apply_apply, toMul_ofMul]
  rw [← ofMul_mul, EmbeddingLike.apply_eq_iff_eq, Units.ext_iff]
  simp
variable {A B : Type} [CommRing A] [CommRing B] [Algebra A B]
def zOf {w : (B ⊗[A] B)ˣ} (hw : UCoc A B w) : Z1 Gm A B :=
  ⟨gmOf (CommRingCat.of (B ⊗[A] B)) (Additive.ofMul w), (mem_cocycles_units_iff w).2 hw⟩
theorem UCoc_mul {w v : (B ⊗[A] B)ˣ} (hw : UCoc A B w) (hv : UCoc A B v) : UCoc A B (w * v) := by
  rw [← mem_cocycles_units_iff, ofMul_mul, map_add]
  exact add_mem ((mem_cocycles_units_iff w).2 hw) ((mem_cocycles_units_iff v).2 hv)
theorem UCoc_inv {w : (B ⊗[A] B)ˣ} (hw : UCoc A B w) : UCoc A B w⁻¹ := by
  rw [← mem_cocycles_units_iff, ofMul_inv, map_neg]
  exact neg_mem ((mem_cocycles_units_iff w).2 hw)
variable (A : Type) [CommRing A]
def cg : ∀ (B : Type) [CommRing B] [Algebra A B], Z1 Gm A B →+ H ℤ (sp A) Gm 1 :=
  Classical.choose (GlobalTheory.T.etale_cocycle_coboundary_iff ℤ Gm A)
def cd : ∀ (B : Type) [CommRing B] [Algebra A B], (B ⊗[A] B)ˣ → CommRing.Pic A :=
  Classical.choose (GlobalTheory.T.pic_faithfullyFlat_descent_unitCocycles A)
variable {A} {B : Type} [CommRing B] [Algebra A B]
variable {A : Type} [CommRing A]
def Rep (x : H ℤ (sp A) Gm 1) (c : CommRing.Pic A) : Prop :=
  ∃ (B : Type) (_ : CommRing B) (_ : Algebra A B) (_ : Algebra.Etale A B) (_ : Module.FaithfullyFlat A B)
    (w : (B ⊗[A] B)ˣ) (hw : UCoc A B w), cg A B (zOf hw) = x ∧ cd A B w = c
end GlobalTheory.EtC.PicardFirstCohomology
namespace GlobalTheory.EtC
end GlobalTheory.EtC
end


