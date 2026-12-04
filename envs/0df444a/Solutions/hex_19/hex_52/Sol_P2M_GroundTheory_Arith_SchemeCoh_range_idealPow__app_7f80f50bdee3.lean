-- Prove2me | solution 1 for P2M_GroundTheory_Arith_SchemeCoh_range_idealPow__app_7f80f50bdee3
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T20:40:02.058339+00:00
-- url     : https://prove2.me/submissions/afc26916-5e9f-4b4d-b816-7461585e9bd7

import Mathlib
import Definitions.hex_5d.hex_d4.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_HasFiniteBiproductsModules
import Definitions.hex_60.hex_f0.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_FormalIdeal
import Theorems.hex_39.hex_b2.Thm_P2M_GroundTheory_Arith_SchemeCoh_idealPowMul___5a364340bdf9
import Theorems.hex_02.hex_2f.Thm_P2M_GroundTheory_Arith_SchemeCoh_quotPow__map_63bc1548a8c0
import Theorems.hex_ce.hex_7d.Thm_GroundTheory_Arith_Etale_openInclLE_left
import Theorems.hex_e1.hex_5d.Thm_GroundTheory_Arith_Etale_openIncl_left
import Theorems.hex_73.hex_bf.Thm_GroundTheory_Arith_SchemeCoh_ProjSpace_awayDegEquiv_apply
import Theorems.hex_d1.hex_db.Thm_GroundTheory_Arith_SchemeCoh_ProjSpace_lval_add
import Theorems.hex_20.hex_73.Thm_GroundTheory_Arith_SchemeCoh_ProjSpace_lval_ofL
import Theorems.hex_9a.hex_8c.Thm_GroundTheory_Arith_SchemeCoh_ProjSpace_lval_sub
import Theorems.hex_a7.hex_26.Thm_GroundTheory_Arith_SchemeCoh_ProjSpace_lval_zero
import Theorems.hex_18.hex_12.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_ext
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_77.hex_53.Thm_GroundTheory_Arith_SchemeCoh_biproduct_app_eq_sum
import Theorems.hex_0e.hex_2c.Thm_P2M_GroundTheory_Arith_SchemeCoh_range_kernel___cokernel___app_b5955bd6202c
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Arith.Etale.openInclLE_left
attribute [local simp] GroundTheory.Arith.Etale.openIncl_left
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjSpace.awayDegEquiv_apply
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjSpace.lval_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjSpace.lval_ofL
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjSpace.lval_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjSpace.lval_zero
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero


attribute [reassoc (attr := simp)] GroundTheory.Arith.SchemeCoh.idealPowMul_ι
attribute [reassoc (attr := simp)] GroundTheory.Arith.SchemeCoh.quotPowπ_map

set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Arith GroundTheory.Arith.SchemeCoh
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace Limits
universe u
noncomputable section
variable {X : Scheme.{u}}
variable {A : Type u} [CommRing A] [IsNoetherianRing A] [X.Over (Spec (.of A))]
attribute [local instance] algebraOfOver
variable (I : Ideal A) (F : X.Modules)
variable [F.IsQuasicoherent]
namespace GroundTheory.Arith.SchemeCoh
theorem _root_.solution {V : X.Opens} (hV : IsAffineOpen V) (n : ℕ) :
    Set.range ((idealPowι I F n).app V) =
      ((Ideal.map (toFunctions V) (I ^ n) • ⊤ : Submodule Γ(X, V) Γ(F, V)) : Set Γ(F, V)) := by
  rw [range_kernel_ι_cokernel_π_app _ hV]
  set g := idealGen (I ^ n)
  let L : (Fin (idealGenNum (I ^ n)) → Γ(F, V)) →ₗ[Γ(X, V)] Γ(F, V) :=
    { toFun := fun x => ∑ k, toFunctions V (g k) • x k
      map_add' := fun x y => by simp [smul_add, Finset.sum_add_distrib]
      map_smul' := fun r x => by simp [Finset.smul_sum, smul_comm r] }
  have h1 : Set.range ((idealSumMap F (I ^ n)).app V) = Set.range L := by
    ext m
    constructor
    · rintro ⟨p, rfl⟩
      refine ⟨fun k => (biproduct.π (fun _ : Fin (idealGenNum (I ^ n)) => F) k).app V p, ?_⟩
      change (∑ k, toFunctions V (g k) •
        (biproduct.π (fun _ : Fin (idealGenNum (I ^ n)) => F) k).app V p) = _
      conv_rhs => rw [biproduct_app_eq_sum _ V p]
      rw [map_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← ConcreteCategory.comp_apply, ← Scheme.Modules.Hom.comp_app, idealSumMap,
        biproduct.ι_desc, smulHom_app_apply]
      rfl
    · rintro ⟨x, rfl⟩
      refine ⟨∑ k, (biproduct.ι (fun _ : Fin (idealGenNum (I ^ n)) => F) k).app V (x k), ?_⟩
      change _ = ∑ k, toFunctions V (g k) • x k
      rw [map_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← ConcreteCategory.comp_apply, ← Scheme.Modules.Hom.comp_app, idealSumMap,
        biproduct.ι_desc, smulHom_app_apply]
      rfl
  rw [h1]
  have h2 : (LinearMap.range L) = Ideal.map (toFunctions V) (I ^ n) • ⊤ := by
    apply le_antisymm
    · rintro _ ⟨x, rfl⟩
      change ∑ k, toFunctions V (g k) • x k ∈ _
      refine Submodule.sum_mem _ fun k _ => Submodule.smul_mem_smul ?_ Submodule.mem_top
      exact Ideal.mem_map_of_mem _ (idealGen_mem _ k)
    · refine Submodule.smul_le.2 fun r hr m _ => ?_
      rw [← span_idealGen (I ^ n), Ideal.map_span, ← Set.range_comp] at hr
      obtain ⟨c, rfl⟩ := (Ideal.mem_span_range_iff_exists_fun).1 hr
      refine ⟨fun k => c k • m, ?_⟩
      simp only [L, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_smul, Function.comp_apply]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [smul_smul, mul_comm]
  rw [← h2]
  rfl
end GroundTheory.Arith.SchemeCoh
