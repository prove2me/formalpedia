-- Prove2me | Definitions.hex_15.hex_75.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_SymmetricLiftOrderSymmetryMultiplicativity
-- name    : Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_SymmetricLiftOrderSymmetryMultiplicativity
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-29T07:22:03.497407+00:00
-- url     : https://prove2.me/theorems/157550c6-a835-5b4a-a5a1-014dce282363
-- title:
--   Symmetric Lift Order Symmetry Multiplicativity
-- statement:
--   Definitions and structural lemmas for Symmetric Lift Order Symmetry Multiplicativity, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/RingsOfIntegers/SymmetricLiftOrderSymmetryMultiplicativity.lean

import Mathlib
import Definitions.hex_bc.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_SmallPointsSubstitutionAlgHomSinglePoint
import Definitions.hex_6c.hex_92.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsThetaGrpPullback
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_45.hex_0d.Thm_GlobalTheory_FormalCalc_formalExp_zero
import Theorems.hex_5a.hex_9e.Thm_GlobalTheory_FormalCalc_formalLog_one
import Theorems.hex_3e.hex_a0.Thm_GlobalTheory_FormalSeries_jacobian_X
import Theorems.hex_3d.hex_4e.Thm_GlobalTheory_FormalSeries_jacobian_apply
import Theorems.hex_ac.hex_6c.Thm_GlobalTheory_FrameBiextId_formalPointSubstitutionSeries_valueAtThreePoints
import Theorems.hex_3c.hex_3f.Thm_GlobalTheory_FrameBiextId_formalPointSubstitutionSeries_valueAtTwoPoints
import Theorems.hex_10.hex_31.Thm_GlobalTheory_FrameBiextId_sq_ac
import Theorems.hex_74.hex_b4.Thm_GlobalTheory_FrameBiextId_sq_gen
import Theorems.hex_5a.hex_7e.Thm_GlobalTheory_constDerivEval_X
import Theorems.hex_61.hex_96.Thm_GlobalTheory_mvEvalAdic_C
import Theorems.hex_65.hex_84.Thm_GlobalTheory_mvEvalAdic_X
import Theorems.hex_c3.hex_ff.Thm_GlobalTheory_mvEvalAdic_coe
import Theorems.hex_bc.hex_70.Thm_GlobalTheory_pderivEval_X
import Theorems.hex_33.hex_45.Thm_P2M_UpperTheory_Reformulated_B_CommonMajorizingLattice_majLattice_common__06b6d465f20d
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_ac.hex_9c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_invGen_isGen
import Theorems.hex_e6.hex_80.Thm_ReciprocityTheory_ChartRestriction_G_DVR_mulGen_isGen
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_1e.hex_5c.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_inv
import Theorems.hex_41.hex_df.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_one
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.FormalCalc.formalExp_zero
attribute [local simp] GlobalTheory.FormalCalc.formalLog_one
attribute [local simp] GlobalTheory.FormalSeries.jacobian_X
attribute [local simp] GlobalTheory.FormalSeries.jacobian_apply
attribute [local simp] GlobalTheory.FrameBiextId.formalPointSubstitutionSeries_valueAtThreePoints
attribute [local simp] GlobalTheory.FrameBiextId.formalPointSubstitutionSeries_valueAtTwoPoints
attribute [local simp] GlobalTheory.FrameBiextId.sq_ac
attribute [local simp] GlobalTheory.FrameBiextId.sq_gen
attribute [local simp] GlobalTheory.constDerivEval_X
attribute [local simp] GlobalTheory.mvEvalAdic_C
attribute [local simp] GlobalTheory.mvEvalAdic_X
attribute [local simp] GlobalTheory.mvEvalAdic_coe
attribute [local simp] GlobalTheory.pderivEval_X
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus


set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ GlobalTheory.PtTie
open ReciprocityTheory.ChartRestriction.G.TB (dAct dLin)
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.PlaceInt
open GlobalTheory.TransUnit
namespace GlobalTheory.TransUnit.Laws
section Alg
variable {Γ₀ Γ F U I : Type} [CommGroup Γ₀] [CommGroup Γ] [CommGroup F] [CommGroup U]
def lam (b : Γ → F) (x y : Γ) : F := b (x * y) * (b x)⁻¹ * (b y)⁻¹ * b 1
def cube (b : Γ → F) (x y z : Γ) : F :=
  b (x * y * z) * (b (x * y))⁻¹ * (b (x * z))⁻¹ * (b (y * z))⁻¹ * b x * b y * b z * (b 1)⁻¹
variable (P : I → (Γ₀ →* Γ)) (b : Γ₀ → F) (w₀ : Γ₀ →* Γ₀) {w : Γ → Γ} (hw : ∀ i x, w (P i x) = P i (w₀ x))
  (M : Subgroup (F × (I → U))) (hM : ∀ q ∈ M, q.1 = 1 → ∀ i j, q.2 i = q.2 j)
  {θ : Γ → Γ → Γ → U} (C : IsCub θ) {ρ : Γ → U}
  (hθ : ∀ x y z, (cube b x y z, fun i => θ (P i x) (P i y) (P i z)) ∈ M)
  (hρ : ∀ x, (b x * (lam b x (w₀ x))⁻¹, fun i => ρ (P i x)) ∈ M)
  {X Y : Γ₀} (hs : ∀ x y, ∃ i, P i X = x ∧ P i Y = y) (k : ℕ)
include hw hM C hθ hρ hs
end Alg
section Pairs
variable {X Y Z : Scheme.{0}} {L : LB X} {z : Z} {J : (Z ⟶ X) → L.ι} {I : Type}
def fs (ψ : Y ⟶ X) : Multiplicative (FreeAbelianGroup (Y ⟶ X)) := Multiplicative.ofAdd (FreeAbelianGroup.of ψ)
theorem oneGen_isGen : (LB.oneGen L (Y := Y)).IsGen := fun _ _ =>
  (map_one _).trans ((congrArg₂ (· * ·) (Fintype.prod_empty _) (map_one _)).trans (_root_.mul_one _)).symm
def pairs (hJ : Good L z J) (r : I → (Z ⟶ Y)) :
    Subgroup (Multiplicative (FreeAbelianGroup (Y ⟶ X)) × (I → (Z.presheaf.stalk z)ˣ)) where
  carrier := {q | ∃ (K : Type) (_ : Fintype K) (φ : K → (Y ⟶ X)) (ε : K → ℤ) (u : LB.Gen (LB.LinComb L φ ε)),
    u.IsGen ∧ ∏ k, fs (φ k) ^ ε k = q.1 ∧ ∀ i, val u (r i) z J = q.2 i}
  one_mem' := ⟨_, _, _, _, LB.oneGen L, oneGen_isGen, Fintype.prod_empty _, fun _ => val_one _⟩
  mul_mem' := by
    rintro p q ⟨K, _, φ, ε, u, hu, f, v⟩ ⟨K', _, φ', ε', u', hu', f', v'⟩
    exact ⟨K ⊕ K', inferInstance, _, _, LB.mulGen L _ _ _ _ u u', DVR.mulGen_isGen _ _ _ _ _ _ _ hu hu',
      (Fintype.prod_sum_type _).trans (congrArg₂ (· * ·) f f'),
      fun i => (val_mul hJ _ _ _).trans (congrArg₂ (· * ·) (v i) (v' i))⟩
  inv_mem' := by
    rintro p ⟨K, _, φ, ε, u, hu, f, v⟩
    refine ⟨K, inferInstance, _, _, LB.invGen L _ _ u, DVR.invGen_isGen _ _ _ _ hu, ?_,
      fun i => (val_inv _ _).trans (congrArg (·⁻¹) (v i))⟩
    simp only [zpow_neg, Finset.prod_inv_distrib, f, Prod.fst_inv]
end Pairs
end GlobalTheory.TransUnit.Laws
namespace GlobalTheory.TransUnit
open Laws
end GlobalTheory.TransUnit


