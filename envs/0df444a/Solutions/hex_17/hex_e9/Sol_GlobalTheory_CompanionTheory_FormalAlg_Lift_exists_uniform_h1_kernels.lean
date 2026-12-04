-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.FormalAlg.Lift.exists_uniform_h1_kernels
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T12:09:19.896678+00:00
-- url     : https://prove2.me/submissions/783acffe-5910-43bb-9e31-2df49959cfc8

import Mathlib
import Definitions.hex_2e.hex_3a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SubPairRight
import Definitions.hex_08.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsHomLocBijectiveGrSum
import Definitions.hex_5d.hex_d8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsFinsetSum
import Definitions.hex_8c.hex_f8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SmulEqZeroOfMem
import Definitions.hex_41.hex_db.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GradedModuleSystemRestrictionStatement
import Definitions.hex_82.hex_88.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CommutingOperatorsUniformKernelStatement
import Definitions.hex_b6.hex_f9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CommutingOperatorsUniformCokernelStatement
import Definitions.hex_fb.hex_a5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CommutingOperatorsKernelLiftStatement
import Definitions.hex_17.hex_b6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UniformFirstCohomologyKernelsExist
import Theorems.hex_32.hex_41.Thm_GlobalTheory_CompanionTheory_FormalAlg_Lift_resTot_self
import Theorems.hex_90.hex_97.Thm_GlobalTheory_CompanionTheory_FormalAlg_Lift_resTot_resTot
import Theorems.hex_ba.hex_e3.Thm_GlobalTheory_CompanionTheory_FormalAlg_Lift_X_smul_bijective_tot
import Theorems.hex_71.hex_b8.Thm_GlobalTheory_AbLaw_CechOne_kerEquiv_val
import Theorems.hex_53.hex_37.Thm_GlobalTheory_AffineThickening_Lifts_one
import Theorems.hex_76.hex_b0.Thm_GlobalTheory_AffineThickening_Lifts_res
import Theorems.hex_e1.hex_dc.Thm_GlobalTheory_CompanionTheory_FormalAlg_Lift_BiOps_map_of
import Theorems.hex_36.hex_52.Thm_GlobalTheory_CompanionTheory_FormalAlg_Lift_BiOps_of_mem_grading
import Theorems.hex_3e.hex_41.Thm_GlobalTheory_CompanionTheory_FormalAlg_Lift_TowerAx_coe_mulKer
import Theorems.hex_88.hex_5b.Thm_GlobalTheory_CompanionTheory_FormalAlg_Lift_TowerAx_comp_resTot
import Theorems.hex_f5.hex_f8.Thm_GlobalTheory_CompanionTheory_FormalAlg_Lift_TowerAx_isGradedMap_resTot
import Theorems.hex_b2.hex_d7.Thm_GlobalTheory_CompanionTheory_FormalAlg_Lift_TowerAx_resTot_of
import Theorems.hex_35.hex_0c.Thm_GlobalTheory_CompanionTheory_FormalAlg_Lift_coord_secMulOn
import Theorems.hex_22.hex_ce.Thm_GlobalTheory_CompanionTheory_FormalAlg_Lift_sub_pair_left
import Theorems.hex_fb.hex_2c.Thm_GlobalTheory_CompanionTheory_FormalAlg_Lift_sub_pair_right
import Theorems.hex_f5.hex_4e.Thm_GlobalTheory_CompanionTheory_FormalAlg_Lift_sub_triple_ij
import Theorems.hex_e0.hex_39.Thm_GlobalTheory_CompanionTheory_FormalAlg_Lift_sub_triple_ik
import Theorems.hex_1e.hex_31.Thm_GlobalTheory_CompanionTheory_FormalAlg_Lift_sub_triple_jk
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_64.hex_27.Thm_GlobalTheory_GrSum_map_of
import Theorems.hex_4b.hex_3b.Thm_GlobalTheory_GrSum_of_mem_grading
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_e5.hex_32.Thm_GlobalTheory_T_commuting_operators_kernel_lift
import Theorems.hex_fc.hex_c6.Thm_GlobalTheory_T_commuting_operators_uniform_cokernel
import Theorems.hex_f0.hex_f9.Thm_GlobalTheory_T_commuting_operators_uniform_kernel
import Theorems.hex_78.hex_a9.Thm_GlobalTheory_T_graded_module_system_restriction
import Theorems.hex_1a.hex_63.Thm_GlobalTheory_Wick_dividedContraction_one
import Theorems.hex_8e.hex_d0.Thm_GlobalTheory_locCubeMap_app_toLocCube
import Theorems.hex_86.hex_4e.Thm_GlobalTheory_locCubeMap_id
import Theorems.hex_18.hex_12.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_ext
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.AbLaw.CechOne.kerEquiv_val
attribute [local simp] GlobalTheory.CompanionTheory.FormalAlg.Lift.BiOps.map_of
attribute [local simp] GlobalTheory.CompanionTheory.FormalAlg.Lift.TowerAx.coe_mulKer
attribute [local simp] GlobalTheory.CompanionTheory.FormalAlg.Lift.TowerAx.resTot_of
attribute [local simp] GlobalTheory.CompanionTheory.FormalAlg.Lift.coord_secMulOn
attribute [local simp] GlobalTheory.Descent.freeIso_hom
attribute [local simp] GlobalTheory.GrSum.map_of
attribute [local simp] GlobalTheory.ProjSpace.gradedMap_apply
attribute [local simp] GlobalTheory.QCoh.Qcqs.appLinearBase_apply
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.Wick.dividedContraction_one
attribute [local simp] GlobalTheory.locCubeMap_app_toLocCube
attribute [local simp] GlobalTheory.locCubeMap_id
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero



set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.AbLaw PositivityTheory.FormalThickening
open GlobalTheory.ProjSpace GlobalTheory.QCoh.Qcqs GlobalTheory.Cartier GlobalTheory.CompanionTheory.FormalAlg GlobalTheory.CompanionTheory.FormalAlg.Lift
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.FormalAlg GlobalTheory.CompanionTheory.FormalAlg.Lift
open TowerAx
namespace GlobalTheory.CompanionTheory.FormalAlg.Lift
theorem _root_.solution : ∀ (ι : Type) [LinearOrder ι] [Fintype ι] (R : Type) [CommRing R] [IsNoetherianRing R] (g : ℕ) (ρ : Fin g → R) (T : ℕ → ℤ → Finset ι → Type) [∀ e t S, AddCommGroup (T e t S)] [∀ e t S, Module R (T e t S)] (res : ∀ e t (S S' : Finset ι), S ⊆ S' → T e t S →ₗ[R] T e t S') (p : ∀ e t S, T (e + 1) t S →ₗ[R] T e t S) (mm : ι → ∀ e t S, T e t S →ₗ[R] T e (t + 1) S) (one : ∀ e (i : ι), T e 0 {i}) (hc : ∀ e S, OperatorsCommute (ι := ι) (R := R) (A := fun t => T e t S) fun j t => mm j e t S), (∀ e t S (h : S ⊆ S) a, res e t S S h a = a) → (∀ e t S S' S'' (h : S ⊆ S') (h' : S' ⊆ S'') a, res e t S' S'' h' (res e t S S' h a) = res e t S S'' (h.trans h') a) → (∀ e t S S' (h : S ⊆ S') a, S.Nonempty → p e t S' (res (e + 1) t S S' h a) = res e t S S' h (p e t S a)) → (∀ j e t S a, S.Nonempty → p e (t + 1) S (mm j (e + 1) t S a) = mm j e t S (p e t S a)) → (∀ j e t S S' (h : S ⊆ S') a, S.Nonempty → res e (t + 1) S S' h (mm j e t S a) - mm j e t S' (res e t S S' h a) ∈ Ideal.span (Set.range ρ) • (⊤ : Submodule R (T e (t + 1) S'))) → (∀ e t S, S.Nonempty → Function.Surjective (p e t S)) → (∀ e t S, S.Nonempty → LinearMap.ker (p e t S) = Ideal.span (Set.range ρ) ^ (e + 1) • ⊤) → (∀ e t S, S.Nonempty → Ideal.span (Set.range ρ) ^ (e + 1) • (⊤ : Submodule R (T e t S)) = ⊥) → (∀ i e t S, i ∈ S → Function.Bijective (mm i e t S)) → (∀ e S j t (a : T e t S), S.Nonempty → res e t S (insert j S) (Finset.subset_insert j S) a = 0 → ∃ k : ℕ, (MvPolynomial.X j : MvPolynomial ι R) ^ k • GrSum.of (hc e S) t a = 0) → (∀ e S j t (b : T e t (insert j S)), S.Nonempty → ∃ (k : ℕ) (t' : ℤ) (a : T e t' S), GrSum.of (hc e (insert j S)) t' (res e t' S (insert j S) (Finset.subset_insert j S) a) = (MvPolynomial.X j : MvPolynomial ι R) ^ k • GrSum.of (hc e (insert j S)) t b) → (∀ e i, p e 0 {i} (one (e + 1) i) = one e i) → (∀ e i t (a : T e t {i}), ∃ (k : ℕ) (q : MvPolynomial ι R) (t' : ℤ) (w : T e t' {i}), w ∈ Ideal.span (Set.range ρ) • (⊤ : Submodule R (T e t' {i})) ∧ (MvPolynomial.X i : MvPolynomial ι R) ^ k • GrSum.of (hc e {i}) t a = q • GrSum.of (hc e {i}) 0 (one e i) + GrSum.of (hc e {i}) t' w) → ∃ t₀ : ℤ, ∀ t, t₀ ≤ t → ∀ e (c : ∀ i j : ι, T (e + 1) t {i, j}), (∀ i j, p e t {i, j} (c i j) = 0) → (∀ i j k, res (e + 1) t {i, j} {i, j, k} (sub_triple_ij i j k) (c i j) + res (e + 1) t {j, k} {i, j, k} (sub_triple_jk i j k) (c j k) = res (e + 1) t {i, k} {i, j, k} (sub_triple_ik i j k) (c i k)) → ∃ b : ∀ i, T (e + 1) t {i}, (∀ i, p e t {i} (b i) = 0) ∧ ∀ i j, c i j = res (e + 1) t {i} {i, j} (sub_pair_left i j) (b i) - res (e + 1) t {j} {i, j} (sub_pair_right i j) (b j) := by
  intro ι _ _ R _ _ g ρ T _ _ res p mm one hc h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13
  have H : TowerAx ρ res p mm := ⟨h3, h4, h5, h6, h7, h8⟩
  obtain ⟨t₀, ht⟩ := GlobalTheory.T.graded_module_system_restriction ι (MvPolynomial (Fin g) R) (H.Tot hc)
    (fun S => (H.ops hc S).grading) (H.resTot hc) (fun S S' h => H.isGradedMap_resTot hc h)
    (resTot_self H hc h1) (resTot_resTot H hc h2)
    (fun i S hi => X_smul_bijective_tot H hc h9 i S hi)
    (GlobalTheory.T.commuting_operators_uniform_kernel ι R g ρ T res p mm hc H h10) (GlobalTheory.T.commuting_operators_uniform_cokernel ι R g ρ T res p mm hc H h11)
    (GlobalTheory.T.commuting_operators_kernel_lift ι R g ρ T res p mm hc H one h12 h13)
  refine ⟨t₀, fun t htt e c hp hcoc => ?_⟩
  have hne (i j : ι) : ({i, j} : Finset ι).Nonempty := ⟨i, Finset.mem_insert_self _ _⟩
  let c' : ∀ i j : ι, H.Tot hc {i, j} := fun i j =>
    (H.ops hc {i, j}).of e t ⟨c i j, (mem_Ks (hne i j)).2 (hp i j)⟩
  obtain ⟨b', -, hcob⟩ := ht t htt c' (fun i j => (H.ops hc {i, j}).of_mem_grading e t _) (by
    intro i j k
    simp only [c', resTot_of, ← map_add]
    exact congrArg _ (Subtype.ext (hcoc i j k)))
  refine ⟨fun i => ((H.ops hc {i}).comp e t (b' i) : T (e + 1) t {i}), fun i =>
    (mem_Ks (Finset.singleton_nonempty i)).1 ((H.ops hc {i}).comp e t (b' i)).2, fun i j => ?_⟩
  have h := congrArg (fun m => (((H.ops hc {i, j}).comp e t m : Ks p e t {i, j}) : T (e + 1) t {i, j}))
    (hcob i j)
  simpa [c', comp_resTot] using h
end GlobalTheory.CompanionTheory.FormalAlg.Lift
