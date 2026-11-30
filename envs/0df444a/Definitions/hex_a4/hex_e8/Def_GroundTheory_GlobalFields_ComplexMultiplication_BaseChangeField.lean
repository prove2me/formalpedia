-- Prove2me | Definitions.hex_a4.hex_e8.Def_GroundTheory_GlobalFields_ComplexMultiplication_BaseChangeField
-- name    : GroundTheory_GlobalFields_ComplexMultiplication_BaseChangeField
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-29T13:30:25.68467+00:00
-- url     : https://prove2.me/theorems/a4e8d23e-73b5-5c49-86dc-39f309490bf3
-- title:
--   Base Change Field
-- statement:
--   Definitions and structural lemmas for Base Change Field, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ComplexMultiplication/BaseChangeField.lean

import Mathlib
import Definitions.hex_86.hex_8e.Def_GroundTheory_GlobalFields_ComplexMultiplication_BaseChangeGalois
import Theorems.hex_3d.hex_69.Thm_GroundTheory_Arith_Abelian_Isogeny_conj_alt_bis
import Theorems.hex_7c.hex_c9.Thm_GroundTheory_Arith_Abelian_Isogeny_conj_y
import Theorems.hex_e4.hex_7a.Thm_GroundTheory_Arith_Abelian_Isogeny_ext_xy
import Theorems.hex_ae.hex_25.Thm_GroundTheory_Arith_Abelian_Isogeny_pointMap_conj
import Theorems.hex_0a.hex_dc.Thm_GroundTheory_Arith_Abelian_galFF_genX
import Theorems.hex_82.hex_bc.Thm_GroundTheory_Arith_Abelian_galFF_genY
import Theorems.hex_8d.hex_f8.Thm_GroundTheory_Arith_Abelian_xOf_neg
import Theorems.hex_d2.hex_84.Thm_GroundTheory_Arith_Abelian_xOf_some
import Theorems.hex_20.hex_85.Thm_GroundTheory_FunctionField_Place_ordHom_apply
import Theorems.hex_e7.hex_2f.Thm_GroundTheory_Global_isogBaseChange_alt
import Theorems.hex_55.hex_dc.Thm_GroundTheory_Global_isogBaseChange_y
import Theorems.hex_c5.hex_07.Thm_GroundTheory_Global_mem_bot_iff_forall_algEquiv_apply_eq
import Theorems.hex_6a.hex_f6.Thm_GroundTheory_Global_ringHom_ext_functionField
import Theorems.hex_7f.hex_57.Thm_GroundTheory_ProfCoh_coe_galRootsOfUnityHom_apply
import Theorems.hex_aa.hex_a9.Thm_GroundTheory_ProfCoh_coe_openNormalSubgroupEquiv_symm_apply
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_c4.hex_e0.Thm_GroundTheory_ProfCoh_openNormalSubgroupEquiv_apply
import Theorems.hex_f9.hex_f8.Thm_P2M_GroundTheory_ProfCoh_galAddInt___apply_e3c2bd0048b0
import Theorems.hex_93.hex_83.Thm_P2M_GroundTheory_ProfCoh_galAddZ___apply_9150def5d083
import Theorems.hex_fb.hex_d7.Thm_P2M_GroundTheory_ProfCoh_galAdd___apply_d57b0a2a1b9a
import Theorems.hex_e6.hex_45.Thm_P2M_GroundTheory_ProfCoh_galRootsOfUnityZ___apply_40a7d6b8f2a7
import Theorems.hex_83.hex_bc.Thm_P2M_GroundTheory_ProfCoh_galRootsOfUnity___apply_600492b04171
import Theorems.hex_43.hex_90.Thm_P2M_GroundTheory_ProfCoh_galUnitsZ___apply_2d4ee74d5783
import Theorems.hex_4a.hex_bf.Thm_P2M_GroundTheory_ProfCoh_galUnits___apply_5e27268f2c21
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
attribute [local simp] GroundTheory.Arith.Abelian.xOf_neg
attribute [local simp] GroundTheory.Arith.Abelian.xOf_some
attribute [local simp] GroundTheory.FunctionField.Place.ordHom_apply
attribute [local simp] GroundTheory.ProfCoh.coe_galRootsOfUnityHom_apply
attribute [local simp] GroundTheory.ProfCoh.coe_openNormalSubgroupEquiv_symm_apply
attribute [local simp] GroundTheory.ProfCoh.isDiscreteRep_apply
attribute [local simp] GroundTheory.ProfCoh.mem_stabilizer
attribute [local simp] GroundTheory.ProfCoh.openNormalSubgroupEquiv_apply
attribute [local simp] P2M_GroundTheory_ProfCoh_galAddInt___apply_e3c2bd0048b0
attribute [local simp] P2M_GroundTheory_ProfCoh_galAddZ___apply_9150def5d083
attribute [local simp] P2M_GroundTheory_ProfCoh_galAdd___apply_d57b0a2a1b9a
attribute [local simp] P2M_GroundTheory_ProfCoh_galRootsOfUnityZ___apply_40a7d6b8f2a7
attribute [local simp] P2M_GroundTheory_ProfCoh_galRootsOfUnity___apply_600492b04171
attribute [local simp] P2M_GroundTheory_ProfCoh_galUnitsZ___apply_2d4ee74d5783
attribute [local simp] P2M_GroundTheory_ProfCoh_galUnits___apply_5e27268f2c21


set_option autoImplicit false
namespace GroundTheory.Global
open Polynomial WeierstrassCurve IntermediateField GroundTheory.Arith.Abelian
open WeierstrassCurve.Affine (Point equation_iff)
universe u
section SlopeTestRemainingChoices
end SlopeTestRemainingChoices
section Galois
variable {F Ω : Type u} [Field F] [Field Ω] [Algebra F Ω] (E : WeierstrassCurve F)
end Galois
section Descent
variable {F Ω : Type u} [Field F] [Field Ω] [IsAlgClosed Ω] [Algebra F Ω]
variable {E E' : WeierstrassCurve F} [E.IsElliptic] [E'.IsElliptic]
end Descent
section OverF
variable {F Ω : Type u} [Field F] [Field Ω] [Algebra F Ω] [DecidableEq Ω]
variable {E E' : WeierstrassCurve F} [E.IsElliptic] [E'.IsElliptic]
omit [DecidableEq Ω] in

theorem galFF_bcEmb (g : Ω ≃ₐ[F] Ω) (f : E.toAffine.FunctionField) :
    galFF E g (bcEmb (F' := Ω) E f) = bcEmb (F' := Ω) E f := by
  have e : (galFF E g).toRingHom.comp (bcEmb (F' := Ω) E).toRingHom =
      (bcEmb (F' := Ω) E).toRingHom := by
    apply ringHom_ext_functionField
    · intro a
      simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
        AlgHom.toRingHom_eq_coe, AlgHom.commutes]
      exact galFF_algebraMap_base E g a
    · simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
        AlgHom.toRingHom_eq_coe, bcEmb_genX]
      exact galFF_genX E g
    · simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
        AlgHom.toRingHom_eq_coe, bcEmb_genY]
      exact galFF_genY E g
  exact DFunLike.congr_fun e f
theorem conj_isogBaseChange (g : Ω ≃ₐ[F] Ω) (φ : Isogeny E E') :
    (isogBaseChange (F' := Ω) φ).conj g = isogBaseChange (F' := Ω) φ :=
  Isogeny.ext_xy (by rw [Isogeny.conj_alt_bis, isogBaseChange_alt, galFF_bcEmb])
    (by rw [Isogeny.conj_y, isogBaseChange_y, galFF_bcEmb])
theorem pointMap_isogBaseChange_galPointsHom [IsAlgClosed Ω] (g : Ω ≃ₐ[F] Ω) (φ : Isogeny E E')
    (R : (E.baseChange Ω).toAffine.Point) :
    (isogBaseChange (F' := Ω) φ).pointMap (galPointsHom F Ω E g R) =
      galPointsHom F Ω E' g ((isogBaseChange (F' := Ω) φ).pointMap R) := by
  have := (isogBaseChange (F' := Ω) φ).pointMap_conj g R
  rwa [conj_isogBaseChange] at this
theorem exists_pointMap_isogBaseChange_eq [PerfectField F] [IsAlgClosed Ω] [DecidableEq F] (φ : Isogeny E E')
    (P : E.toAffine.Point) :
    ∃ P' : E'.toAffine.Point,
      (isogBaseChange (F' := Ω) φ).pointMap (constMap E Ω P) = constMap E' Ω P' := by
  set Q := (isogBaseChange (F' := Ω) φ).pointMap (constMap E Ω P)
  have hfix : ∀ g : Ω ≃ₐ[F] Ω, galPointsHom F Ω E' g Q = Q := by
    intro g
    rw [← pointMap_isogBaseChange_galPointsHom]
    congr 1
    exact map_constMap E (g : Ω →ₐ[F] Ω) P
  cases hQ : Q with
  | zero => exact ⟨0, (map_zero (constMap E' Ω)).symm⟩
  | some u v h =>
    rw [hQ] at hfix
    have key : ∀ g : Ω ≃ₐ[F] Ω, g u = u ∧ g v = v := by
      intro g
      have := hfix g
      obtain ⟨h', e⟩ := galPointsHom_some F Ω E' g h
      rw [e] at this
      exact ⟨(Point.some.inj this).1, (Point.some.inj this).2⟩
    have hu : u ∈ (⊥ : IntermediateField F Ω) :=
      mem_bot_iff_forall_algEquiv_apply_eq.mpr fun g => (key g).1
    have hv : v ∈ (⊥ : IntermediateField F Ω) :=
      mem_bot_iff_forall_algEquiv_apply_eq.mpr fun g => (key g).2
    obtain ⟨a, rfl⟩ := IntermediateField.mem_bot.mp hu
    obtain ⟨b, rfl⟩ := IntermediateField.mem_bot.mp hv
    have hab : E'.toAffine.Nonsingular a b :=
      (E'.toAffine.baseChange_nonsingular (f := Algebra.ofId F Ω) (algebraMap F Ω).injective a b).mp h
    exact ⟨.some a b hab, rfl⟩
variable (Ω) in

noncomputable def pointHomOver [PerfectField F] [IsAlgClosed Ω] [DecidableEq F] (φ : Isogeny E E') :
    E.toAffine.Point →+ E'.toAffine.Point :=
  AddMonoidHom.mk' (fun P => (exists_pointMap_isogBaseChange_eq (Ω := Ω) φ P).choose)
    (fun P₁ P₂ => by
      apply constMap_injective E' Ω
      have e₃ := (exists_pointMap_isogBaseChange_eq (Ω := Ω) φ (P₁ + P₂)).choose_spec
      have e₁ := (exists_pointMap_isogBaseChange_eq (Ω := Ω) φ P₁).choose_spec
      have e₂ := (exists_pointMap_isogBaseChange_eq (Ω := Ω) φ P₂).choose_spec
      rw [map_add (constMap E' Ω), ← e₃, ← e₁, ← e₂, map_add (constMap E Ω),
        Isogeny.pointMap_add])
end OverF
end GroundTheory.Global


