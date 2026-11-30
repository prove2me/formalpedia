-- Prove2me | Definitions.hex_21.hex_e6.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_FrTanPf
-- name    : Formalism_SharpRestriction_Divisibility_GeneratorPowers_FrTanPf
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T19:32:36.64046+00:00
-- url     : https://prove2.me/theorems/21e64a80-6149-549a-b770-f7b8223af597
-- title:
--   Fr Tan Pf
-- statement:
--   Definitions and structural lemmas for Fr Tan Pf, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/GeneratorPowers/FrTanPf.lean

import Definitions.hex_47.hex_03.Def_Formalism_LocalToGlobal_ProjectiveLattices_SatLeaves
import Definitions.hex_76.hex_d7.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ChartTransportSt
import Definitions.hex_92.hex_8e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_FrTanAlg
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
set_option autoImplicit false
noncomputable section
namespace Formalism.MainNotions.ModuliIntegralCharts.H1.FrTan
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
attribute [local instance] Over.cartesianMonoidalCategory
section Tan
variable {X0 : Scheme.{0}} {S : Type} [CommRing S] (x0 : Sp S ⟶ X0) (G : Over X0) [GrpObj G] [IsCommMonObj G]
def tanSub : Subgroup (overAt x0 (DualNumber S) ⟶ G) where
  carrier := {W | smT x0 0 W = 1}
  mul_mem' {u w} hu hw := by
    have hu : smT x0 0 u = 1 := hu
    have hw : smT x0 0 w = 1 := hw
    show smT x0 0 (u * w) = 1
    rw [smT_mul, hu, hw, _root_.mul_one]
  one_mem' := smT_one' x0 0
  inv_mem' {W} hW := by
    have hW : smT x0 0 W = 1 := hW
    show smT x0 0 W⁻¹ = 1
    have h := map_inv (smHom x0 (G := G) 0) W
    change smT x0 0 W⁻¹ = (smT x0 0 W)⁻¹ at h
    rw [h, hW, inv_one]
abbrev TanM := Additive (tanSub x0 G)
variable {x0 G}
def tv (m : TanM x0 G) : overAt x0 (DualNumber S) ⟶ G := (Additive.toMul m : tanSub x0 G)
theorem tv_zero' (m : TanM x0 G) : smT x0 0 (tv m) = 1 := (Additive.toMul m).2
def mkT (W : overAt x0 (DualNumber S) ⟶ G) (h : smT x0 0 W = 1) : TanM x0 G := Additive.ofMul ⟨W, h⟩
theorem tv_injective : Function.Injective (tv (x0 := x0) (G := G)) := fun _ _ h => Subtype.ext h
theorem tv_add (m m' : TanM x0 G) : tv (m + m') = tv m * tv m' := rfl
instance : Module S (TanM x0 G) where
  smul a m := mkT (smT x0 a (tv m)) (by rw [smT_smT, zero_mul]; exact tv_zero' m)
  one_smul m := tv_injective (smT_unit x0 (tv m))
  mul_smul a b m := tv_injective (smT_smT x0 a b (tv m)).symm
  smul_zero a := tv_injective (smT_one' x0 a)
  smul_add a m m' := tv_injective (smT_mul x0 a (tv m) (tv m'))
  add_smul a b m := tv_injective (smT_add x0 (tv m) (tv_zero' m) a b)
  zero_smul m := tv_injective (tv_zero' m)
def postL (φ : G ⟶ G) [IsMonHom φ] : Module.End S (TanM x0 G) where
  toFun m := mkT (tv m ≫ φ) (by rw [smT_post, tv_zero' m, MonObj.one_comp])
  map_add' m m' := tv_injective (MonObj.mul_comp (tv m) (tv m') φ)
  map_smul' a m := tv_injective (smT_post x0 a (tv m) φ).symm
theorem tv_postL (φ : G ⟶ G) [IsMonHom φ] (m : TanM x0 G) : tv (postL φ m) = tv m ≫ φ := rfl
def actL {O : Type} [CommRing O] (ρ : OAct O G) : O →+* Module.End S (TanM x0 G) where
  toFun a := letI := ρ.hom a; postL (ρ.act a)
  map_one' := LinearMap.ext fun m => tv_injective (by
    rw [tv_postL, ρ.one, Category.comp_id]; rfl)
  map_mul' a b := LinearMap.ext fun m => tv_injective (by
    rw [Module.End.mul_apply, tv_postL, tv_postL, tv_postL, mul_comm a b, ρ.mul, Category.assoc])
  map_zero' := LinearMap.ext fun m => tv_injective (by
    have h0 : ρ.act 0 = 1 := by
      have h := ρ.add 0 0
      rw [add_zero] at h
      have h' : ρ.act 0 * ρ.act 0 = ρ.act 0 * 1 := by rw [_root_.mul_one]; exact h.symm
      exact mul_left_cancel h'
    rw [tv_postL, h0, MonObj.comp_one]; rfl)
  map_add' a b := LinearMap.ext fun m => tv_injective (by
    rw [LinearMap.add_apply, tv_add, tv_postL, tv_postL, tv_postL, ρ.add, MonObj.comp_mul])
end Tan
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
end Formalism.MainNotions.ModuliIntegralCharts.H1.FrTan


