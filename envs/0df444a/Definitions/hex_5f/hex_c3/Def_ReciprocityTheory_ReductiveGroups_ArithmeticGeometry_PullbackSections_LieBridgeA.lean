-- Prove2me | Definitions.hex_5f.hex_c3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_LieBridgeA
-- name    : ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_LieBridgeA
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T19:23:29.731158+00:00
-- url     : https://prove2.me/theorems/5fc3fca9-691f-5902-87a5-b11ebb7a1721
-- title:
--   Lie Bridge A
-- statement:
--   Definitions and structural lemmas for Lie Bridge A, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/PullbackSections/LieBridgeA.lean

import Definitions.hex_47.hex_03.Def_Formalism_LocalToGlobal_ProjectiveLattices_SatLeaves
import Theorems.hex_a0.hex_26.Thm_Formalism_BasicNotions_DGamDef_one
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_ef.hex_5e.Thm_Formalism_GradedWeylDivisibility_CoeffHom_one
import Theorems.hex_a1.hex_26.Thm_Formalism_L2_Pj_smT_unit
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace ReciprocityTheory.ChartRestriction.G.PullbackSections
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj Formalism.L2.Pj
open ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
section Tan
variable {X0 : Scheme.{0}} {S : Type} [CommRing S] (x0 : Sp S ⟶ X0) (G : Over X0) [GrpObj G] [IsCommMonObj G]
def tanSub : Subgroup (overAt x0 (DualNumber S) ⟶ G) := (smHom (G := G) x0 0).ker
theorem mem_tanSub {v : overAt x0 (DualNumber S) ⟶ G} : v ∈ tanSub x0 G ↔ smT x0 0 v = 1 := MonoidHom.mem_ker
abbrev TanM : Type := Additive (tanSub x0 G)
variable {x0 G}
def tv (v : TanM x0 G) : overAt x0 (DualNumber S) ⟶ G := ((Additive.toMul v : tanSub x0 G) : overAt x0 (DualNumber S) ⟶ G)
theorem tv_mem (v : TanM x0 G) : smT x0 0 (tv v) = 1 := (mem_tanSub x0 G).1 (Additive.toMul v).2
theorem tanM_ext {u v : TanM x0 G} (h : tv u = tv v) : u = v := Additive.toMul.injective (Subtype.ext h)
def mkT (v : overAt x0 (DualNumber S) ⟶ G) (h : smT x0 0 v = 1) : TanM x0 G := Additive.ofMul ⟨v, (mem_tanSub x0 G).2 h⟩
theorem smT_mem (a : S) (v : TanM x0 G) : smT x0 0 (smT x0 a (tv v)) = 1 := by
  rw [smT_smT, zero_mul, tv_mem]
instance : SMul S (TanM x0 G) := ⟨fun a v => mkT (smT x0 a (tv v)) (smT_mem a v)⟩
instance : Module S (TanM x0 G) where
  one_smul v := tanM_ext (smT_unit x0 _)
  mul_smul a b v := tanM_ext (smT_smT x0 a b (tv v)).symm
  smul_zero a := tanM_ext (smT_one' x0 a)
  smul_add a u v := tanM_ext (smT_mul x0 a (tv u) (tv v))
  add_smul a b v := tanM_ext (smT_add x0 (tv v) (tv_mem v) a b)
  zero_smul v := tanM_ext (tv_mem v)
def actL (φ : G ⟶ G) [IsMonHom φ] : TanM x0 G →ₗ[S] TanM x0 G where
  toFun v := mkT (tv v ≫ φ) (by rw [smT_post, tv_mem, MonObj.one_comp])
  map_add' u v := tanM_ext (MonObj.mul_comp (tv u) (tv v) φ)
  map_smul' a v := tanM_ext (smT_post x0 a (tv v) φ).symm
theorem oact_zero {O : Type} [CommRing O] (A : OAct O G) : A.act 0 = 1 := by
  have h := A.add 0 0
  rw [add_zero] at h
  exact mul_eq_left.1 h.symm
def actR {O : Type} [CommRing O] (A : OAct O G) : O →+* Module.End S (TanM x0 G) where
  toFun a := @actL _ _ _ x0 G _ _ (A.act a) (A.hom a)
  map_one' := LinearMap.ext fun v => tanM_ext (by
    show tv v ≫ A.act 1 = tv v
    rw [A.one, Category.comp_id])
  map_mul' a b := LinearMap.ext fun v => tanM_ext (by
    show tv v ≫ A.act (a * b) = (tv v ≫ A.act b) ≫ A.act a
    rw [mul_comm a b, A.mul, Category.assoc])
  map_zero' := LinearMap.ext fun v => tanM_ext (by
    show tv v ≫ A.act 0 = 1
    rw [oact_zero A, MonObj.comp_one])
  map_add' a b := LinearMap.ext fun v => tanM_ext (by
    show tv v ≫ A.act (a + b) = (tv v ≫ A.act a) * (tv v ≫ A.act b)
    rw [A.add, MonObj.comp_mul])
end Tan
end ReciprocityTheory.ChartRestriction.G.PullbackSections


