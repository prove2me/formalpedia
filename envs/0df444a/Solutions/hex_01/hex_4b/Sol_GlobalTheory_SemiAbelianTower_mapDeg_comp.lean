-- Prove2me | solution 1 for GlobalTheory.SemiAbelianTower.mapDeg_comp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T06:07:02.540022+00:00
-- url     : https://prove2.me/submissions/fe6b7182-af69-4cfb-94d9-951ee308ff69

import Mathlib
import Definitions.hex_86.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPdivGroupForPoint
import Definitions.hex_db.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_MapDegreeEqExpCharPowMulCardKernel
import Definitions.hex_ed.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsIsPullbackPow
import Definitions.hex_98.hex_98.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_FinrankSecPullSandwich
import Definitions.hex_71.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFiniteAndFlatTorsion
import Definitions.hex_8e.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MapDegEqPowMulCard
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_c6.hex_82.Thm_GlobalTheory_FinEt_IsSplitOfRank_finrank_eq
import Theorems.hex_fc.hex_77.Thm_GlobalTheory_Forms_SymSq_finrank_eq
import Theorems.hex_6c.hex_c7.Thm_GlobalTheory_FunDescent_app_injective
import Theorems.hex_73.hex_b9.Thm_GlobalTheory_Retract_surjective
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_9e.hex_65.Thm_GlobalTheory_ZV_MapDeg_finrank_eq
import Theorems.hex_bd.hex_2d.Thm_GlobalTheory_ZV_MapDeg_of_isFinite
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
import Theorems.hex_cf.hex_29.Thm_P2M_GlobalTheory_exists_algEquiv_pi_henselianLocalRing__cbd881570b99
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_8b.hex_1d.Thm_P2M_GlobalTheory_pic_groupAlgebra_of_isIntegrallyClosed__4f9bdb8fe068
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj CategoryTheory.MonObj TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Pdiv ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.PDiv GlobalTheory.PDivGroup GlobalTheory.ZV GlobalTheory.DegKer
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.SemiAbelianTower
namespace GlobalTheory.SemiAbelianTower
theorem _root_.solution {X Y Z : Scheme.{0}} [IsIntegral X] [IsIntegral Y] [IsIntegral Z] (φ : X ⟶ Y) (ψ : Y ⟶ Z)
    [IsFinite φ] [IsFinite ψ] [Surjective φ] [Surjective ψ] {D E : ℕ} (hD : MapDeg φ D) (hE : MapDeg ψ E) :
    MapDeg (φ ≫ ψ) (E * D) := by
  refine MapDeg.of_isFinite fun U hU hne => ?_
  obtain ⟨z, hz⟩ := hne
  obtain ⟨y, rfl⟩ := ψ.surjective z
  obtain ⟨x, rfl⟩ := φ.surjective y
  haveI : Nonempty U := ⟨⟨_, hz⟩⟩
  haveI : Nonempty (ψ ⁻¹ᵁ U) := ⟨⟨φ x, hz⟩⟩
  haveI : Nonempty (φ ⁻¹ᵁ ψ ⁻¹ᵁ U) := ⟨⟨x, hz⟩⟩
  letI := (ψ.app U).hom.toAlgebra
  letI := (φ.app (ψ ⁻¹ᵁ U)).hom.toAlgebra
  letI : Algebra Γ(Z, U) Γ(X, φ ⁻¹ᵁ ψ ⁻¹ᵁ U) := ((φ ≫ ψ).app U).hom.toAlgebra
  haveI : IsScalarTower Γ(Z, U) Γ(Y, ψ ⁻¹ᵁ U) Γ(X, φ ⁻¹ᵁ ψ ⁻¹ᵁ U) := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : Module.Finite Γ(Z, U) Γ(Y, ψ ⁻¹ᵁ U) := ψ.finite_app U hU
  haveI := IsSchemeTheoreticallyDominant.of_isDominant φ
  haveI := IsSchemeTheoreticallyDominant.of_isDominant ψ
  haveI : FaithfulSMul Γ(Z, U) Γ(Y, ψ ⁻¹ᵁ U) :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr (ψ.app_injective U)
  haveI : FaithfulSMul Γ(Y, ψ ⁻¹ᵁ U) Γ(X, φ ⁻¹ᵁ ψ ⁻¹ᵁ U) :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr (φ.app_injective _)
  rw [← hE.finrank_eq U hU ⟨_, hz⟩, ← hD.finrank_eq _ (hU.preimage ψ) ⟨φ x, hz⟩]
  exact (Module.finrank_mul_finrank' Γ(X, φ ⁻¹ᵁ ψ ⁻¹ᵁ U)).symm
end GlobalTheory.SemiAbelianTower
