-- Prove2me | Definitions.hex_dc.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCpLinComb
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCpLinComb
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-11T18:06:00.174696+00:00
-- url     : https://prove2.me/theorems/dc4f9298-349e-5fb3-a225-b283fa3d6e1c
-- title:
--   Exists Cp Lin Comb
-- statement:
--   Definitions and structural lemmas for Exists Cp Lin Comb, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsCpLinComb.lean

import Mathlib
import Definitions.hex_bc.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_E8LB
import Definitions.hex_7b.hex_04.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_FinalTheorems
import Definitions.hex_4f.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_PointEqOfSubsingleton
import Definitions.hex_11.hex_98.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_ToATotal
import Definitions.hex_d6.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissiblePadicIntMaximalIdeal
import Definitions.hex_11.hex_c8.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_MorAlgSt
import Definitions.hex_c8.hex_0f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsMonHomOfMul
import Theorems.hex_76.hex_b0.Thm_GlobalTheory_AffineThickening_Lifts_res
import Theorems.hex_95.hex_3e.Thm_GlobalTheory_SS_FrobField_Q_res
import Theorems.hex_86.hex_64.Thm_GlobalTheory_SS_FrobLB_Fix_gm
import Theorems.hex_52.hex_48.Thm_GlobalTheory_SS_OrdProd_JacEq_res
import Theorems.hex_9a.hex_8a.Thm_GlobalTheory_UnifPullRig_CompatAlong_stalk
import Theorems.hex_98.hex_ae.Thm_GlobalTheory_UnifPullRig_RigAlong_stalk
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
import Theorems.hex_cf.hex_29.Thm_P2M_GlobalTheory_exists_algEquiv_pi_henselianLocalRing__cbd881570b99
import Theorems.hex_92.hex_2d.Thm_P2M_GlobalTheory_exists_baseChange_injective_of_dense__4624a04d1828
import Theorems.hex_84.hex_07.Thm_P2M_GlobalTheory_exists_baseChange_surjective_of_dense__a932f7bbd364
import Theorems.hex_ee.hex_18.Thm_P2M_GlobalTheory_exists_etale_lift_of_etale__a24e3223580a
import Theorems.hex_25.hex_b4.Thm_P2M_GlobalTheory_exists_etale_lift_of_isSeparable__dcb8f7dde308
import Theorems.hex_b7.hex_f0.Thm_P2M_GlobalTheory_exists_free_tensor_of_isUnit__5f2cbf569555
import Theorems.hex_64.hex_cf.Thm_P2M_GlobalTheory_exists_pow_smul_mem_range_of_surjective_baseChange__8fa7102229f8
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254
import Theorems.hex_53.hex_30.Thm_P2M_GlobalTheory_generic_freeness__a4725f454720
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_8b.hex_1d.Thm_P2M_GlobalTheory_pic_groupAlgebra_of_isIntegrallyClosed__4f9bdb8fe068
import Theorems.hex_6d.hex_36.Thm_P2M_ReciprocityTheory_L2DbarEstimates_Y_grow__0127ce8a0150
import Theorems.hex_33.hex_45.Thm_P2M_UpperTheory_Reformulated_B_CommonMajorizingLattice_majLattice_common__06b6d465f20d
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
namespace GlobalTheory.LinCombCP
variable {X Y Y' Z : Scheme.{0}} {L : LB X}
section Prod
variable {K I : Type} [Fintype K] [Fintype I] (φ : K → I → (Y ⟶ X)) (ε : I → ℤ) (n : K → ℤ)
theorem prod_le (j : K × I → L.ι) (k : K) :
    LB.wchart L (fun p : K × I => φ p.1 p.2) j ≤ LB.wchart L (φ k) (fun i => j (k, i)) := fun _ hy =>
  Set.mem_iInter.2 fun i => Set.mem_iInter.1 hy (k, i)
def prodGen (t : ∀ k, LB.Gen (LB.LinComb L (φ k) ε)) :
    LB.Gen (LB.LinComb L (fun p : K × I => φ p.1 p.2) (fun p => n p.1 * ε p.2)) :=
  ⟨fun j => ∏ k, res (prod_le φ j k) ((t k).s (fun i => j (k, i))) ^ n k⟩
end Prod
section Nest
variable {K I : Type} [Fintype K] [Fintype I] (φ : K → (Y ⟶ X)) (ε : K → ℤ) (ψ : I → (Y' ⟶ Y)) (δ : I → ℤ)
theorem nest_le (jj : I → K → L.ι) :
    LB.wchart (LB.LinComb L φ ε) ψ jj ≤
      LB.wchart L (fun p : I × K => ψ p.1 ≫ φ p.2) (fun p => jj p.1 p.2) := fun _ hy =>
  Set.mem_iInter.2 fun p => Set.mem_iInter.1 (Set.mem_iInter.1 hy p.1) p.2
def nestGen (v : LB.Gen (LB.LinComb L (fun p : I × K => ψ p.1 ≫ φ p.2) (fun p => ε p.2 * δ p.1))) :
    LB.Gen (LB.LinComb (LB.LinComb L φ ε) ψ δ) :=
  ⟨fun jj => res (nest_le φ ε ψ jj) (v.s (fun p => jj p.1 p.2))⟩
def chg (JM : (Z ⟶ Y) → (K → L.ι)) (J : (Z ⟶ X) → L.ι) (z : Z) (χ : Z ⟶ Y) : (Z.presheaf.stalk z)ˣ :=
  ∏ k, gm (χ ≫ φ k) z _ (L.g (JM χ k) (J (χ ≫ φ k))) ^ ε k
end Nest
section Cub
variable {A A' U : Type} [CommGroup A] [CommGroup A'] [CommGroup U]
end Cub
end GlobalTheory.LinCombCP
end
noncomputable section
namespace GlobalTheory.LinCombCP
section Main
variable {S : Scheme.{0}} {G₀ H : Over S} [GrpObj G₀] [IsCommMonObj G₀] [GrpObj H] [IsCommMonObj H]
def postHom (g : H ⟶ G₀) [IsMonHom g] (T : Over S) : (T ⟶ H) →* (T ⟶ G₀) :=
  MonoidHom.mk' (· ≫ g) fun x y => MonObj.mul_comp x y g
abbrev cpLB (P : UU.CP G₀) {K : Type} [Fintype K] (f : K → (H ⟶ G₀)) (ε : K → ℤ) : LB H.left :=
  LB.LinComb P.L.L (fun k => (f k).left) ε
end Main
end GlobalTheory.LinCombCP
end


