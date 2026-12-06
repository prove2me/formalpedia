-- Prove2me | solution 1 for GlobalTheory.NL.BaseField.N_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-05T18:48:33.045904+00:00
-- url     : https://prove2.me/submissions/25b14f3d-7afd-4a07-9984-64961ee120eb

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_2f.hex_f3.Def_Formalism_SharpRestriction_LevelLetterCocycles_UsedLocalConclusion
import Definitions.hex_49.hex_df.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NotFullBot
import Definitions.hex_38.hex_44.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnitSumTensorDualOfCrys
import Definitions.hex_63.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsBaseChangeSpan
import Theorems.hex_eb.hex_03.Thm_GlobalTheory_NL_BaseField_isBaseChange_span
import Theorems.hex_ff.hex_79.Thm_GlobalTheory_NL_BaseField_map_id_smul
import Theorems.hex_9d.hex_a8.Thm_GlobalTheory_NL_BaseField_map_id_comm
import Theorems.hex_66.hex_21.Thm_GlobalTheory_NL_BaseField_map_id_symm
import Theorems.hex_43.hex_cd.Thm_GlobalTheory_NL_BaseField_jD_smulA
import Theorems.hex_d9.hex_f1.Thm_CrisExtensionUnit_Bridge_CrisLoc_CrisExtensionUnitLemmas_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_dd.hex_d6.Thm_GlobalTheory_BoundedPowerSeriesDisc_evalBounded_C
import Theorems.hex_2a.hex_94.Thm_GlobalTheory_BoundedPowerSeriesDisc_evalBounded_X
import Theorems.hex_00.hex_16.Thm_GlobalTheory_Decompl_Near_add
import Theorems.hex_2d.hex_74.Thm_GlobalTheory_Decompl_Near_zero
import Theorems.hex_70.hex_f3.Thm_GlobalTheory_Decompl_crd_tmul
import Theorems.hex_f4.hex_e0.Thm_GlobalTheory_HasTriangularWeight_smul
import Theorems.hex_55.hex_26.Thm_GlobalTheory_WachTensor_exists_basis_jD
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_30.hex_e8.Thm_Reformulated_AutPerF_BcrisPlus_liftFracWitt_algebraMap
import Theorems.hex_aa.hex_eb.Thm_Reformulated_AutPerF_BcrisPlus_theta_algebraMap
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_cc.hex_11.Thm_Reformulated_AutPerF_Bcris_toBdR_algebraMap_padic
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
import Theorems.hex_81.hex_a5.Thm_Reformulated_AutPerF_Bst_monodromy_u
import Theorems.hex_a7.hex_f0.Thm_Reformulated_AutPerF_Bst_polynomialEquiv_C
import Theorems.hex_93.hex_32.Thm_Reformulated_AutPerF_Bst_polynomialEquiv_X
import Theorems.hex_1c.hex_d6.Thm_Reformulated_AutPerF_Bst_toBdR_algebraMap
import Theorems.hex_9e.hex_63.Thm_Reformulated_AutPerF_Bst_toBdR_algebraMap_padic
import Theorems.hex_1b.hex_8b.Thm_Reformulated_AutPerF_Bst_toBdR_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_b4.hex_18.Thm_Reformulated_AutPerF_PFlat_div_self
import Theorems.hex_e4.hex_d8.Thm_Reformulated_AutPerF_PFlat_twist_div
import Theorems.hex_e5.hex_ba.Thm_Reformulated_AutPerF_PFlat_twist_div_self
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_0e.hex_48.Thm_Reformulated_AutPerF_thetaC_algClToBdRPlus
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
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.BoundedPowerSeriesDisc.evalBounded_C
attribute [local simp] GlobalTheory.BoundedPowerSeriesDisc.evalBounded_X
attribute [local simp] GlobalTheory.Decompl.crd_tmul
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.Bcris.toBdR_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BcrisPlus.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.BcrisPlus.theta_algebraMap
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
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_u
attribute [local simp] Reformulated.AutPerF.Bst.polynomialEquiv_C
attribute [local simp] Reformulated.AutPerF.Bst.polynomialEquiv_X
attribute [local simp] Reformulated.AutPerF.Bst.toBdR_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.toBdR_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.toBdR_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.PFlat.div_self
attribute [local simp] Reformulated.AutPerF.PFlat.twist_div
attribute [local simp] Reformulated.AutPerF.PFlat.twist_div_self
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_algClToBdRPlus
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus



set_option autoImplicit false
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct GlobalTheory.NL Formalism.MainNotions.DeltaInvariantLattices GlobalTheory.WachTensor
noncomputable section
open GlobalTheory GlobalTheory.NL GlobalTheory.NL.BaseField
variable {G G' : Type} [Group G] [TopologicalSpace G] [Group G'] [TopologicalSpace G']
    {Qp K₀ K K₀' K' : Type} [Field Qp] [Field K₀] [Field K] [Field K₀'] [Field K']
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    [Algebra Qp K₀'] [Algebra Qp K'] [Algebra K₀' K'] [IsScalarTower Qp K₀' K']
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    [Algebra K₀' B] [IsScalarTower Qp K₀' B] [Algebra K₀' BdR] [Algebra K' BdR] [IsScalarTower Qp K' BdR]
    [IsScalarTower K₀' K' BdR] [IsScalarTower Qp K₀' BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {PD' : PeriodData G' Qp K₀' K' B BdR} {LL O : Type} [Field LL] [Algebra Qp LL]
    [CommRing O] [Algebra O LL] [TopologicalSpace LL] {v : AddValuation LL (WithTop ℚ)} {n n' : ℕ}
    {W : LocWach PD LL O v n} {W' : LocWach PD' LL O v n'} {RA RW : Type} [CommRing RA] [CommRing RW] [Algebra O RA]
    [Algebra O RW] {inclR : RA →ₐ[O] RW} {φR : RW →ₐ[O] RW} {gR : G → (RW →ₐ[O] RW)} {gR' : G' → (RW →ₐ[O] RW)}
    {πA : RA} (E : EtTie W RA RW inclR φR gR πA) (E' : EtTie W' RA RW inclR φR gR' πA)
namespace GlobalTheory.NL.BaseField
theorem _root_.solution (T : LocLat G Qp LL O) (T' : LocLat G' Qp LL O) (e : ↥T'.L.T ≃ₗ[O] ↥T.L.T)
    (hT : IsCrys PD T.ρ) (h10 : p10 W' T') {r : ℕ} (b : Module.Basis (Fin r) (LetA O n) ↥(W.N T))
    (hinj : Function.Injective E'.ioE)
    (hA : ∀ a, ∃ a', E'.io a' = E.io a) (hA' : ∀ a', ∃ a, E.io a = E'.io a')
    (hE : ∀ x, ∃ x', E'.ioE x' = E.ioE x) (hQ : E'.io W'.Q = E.io W.Q)
    (hD : ∀ x, ∃ x', TensorProduct.map (LinearMap.id : RW →ₗ[O] RW) e.toLinearMap (E'.jD T' x') = E.jD T x)
    (hD' : ∀ x', ∃ x, E.jD T x = TensorProduct.map (LinearMap.id : RW →ₗ[O] RW) e.toLinearMap (E'.jD T' x'))
    (hG : ∀ g' : G', ∃ g : G, gR g = gR' g' ∧ ∀ t, e (T'.actT g' t) = T.actT g (e t)) :
    TensorProduct.map (LinearMap.id : RW →ₗ[O] RW) e.toLinearMap '' (E'.jD T' '' (W'.N T' : Set (W'.DD T'))) =
      E.jD T '' (W.N T : Set (W.DD T)) := by
  let J : W'.DD T' →ₗ[O] TW RW T :=
    (TensorProduct.map (LinearMap.id : RW →ₗ[O] RW) e.toLinearMap) ∘ₗ E'.jD T'
  have hJ : ∀ x, TensorProduct.map (LinearMap.id : RW →ₗ[O] RW) e.toLinearMap (E'.jD T' x) = J x := fun _ => rfl
  simp only [hJ] at hD hD'
  have Jinj : Function.Injective J := fun x y h => E'.jD_inj T' (by
    rw [← map_id_symm e (E'.jD T' x), hJ, h, ← hJ, map_id_symm])
  have JE : ∀ (c : W'.EE) x, J (c • x) = E'.ioE c • J x := fun c x => by
    rw [← hJ, E'.jD_smul, map_id_smul, hJ]
  have JA : ∀ (c : LetA O n') x, J (c • x) = inclR (E'.io c) • J x := fun c x => by
    rw [← hJ, jD_smulA, map_id_smul, hJ]
  have Jφ : ∀ x, J (W'.φD T' x) = TWmap φR T (J x) := fun x => by
    rw [← hJ, E'.jD_φ, TWmap, map_id_comm e.toLinearMap _ LinearMap.id LinearMap.id (fun _ => rfl), hJ, TWmap]
  choose ψ hψ using hD
  choose θ hθ using hA
  choose θ' hθ' using hA'
  choose θE hθE using hE
  obtain ⟨C, hC⟩ := exists_basis_jD E T ((W.N_base T hT).basis b)
  have hb : ∀ j, (W.N_base T hT).basis b j = (b j : W.DD T) := fun j => by
    rw [IsBaseChange.basis_apply b (W.N_base T hT) j]; rfl
  have hli : LinearIndependent W'.EE fun j => ψ (b j : W.DD T) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc j
    have h1 := congrArg J hc
    simp only [map_sum, JE, hψ, map_zero, ← hb, ← hC] at h1
    exact hinj ((Fintype.linearIndependent_iff.1 C.linearIndependent _ h1 j).trans (map_zero _).symm)
  have hsp : ⊤ ≤ Submodule.span W'.EE (Set.range fun j => ψ (b j : W.DD T)) := by
    intro y _
    obtain ⟨x, hx⟩ := hD' y
    refine (Submodule.mem_span_range_iff_exists_fun _).2
      ⟨fun j => θE (((W.N_base T hT).basis b).repr x j), Jinj ?_⟩
    rw [← hx]
    conv_rhs => rw [← ((W.N_base T hT).basis b).sum_repr x]
    simp only [map_sum, JE, E.jD_smul, hθE, hψ, hb]
  let c := Module.Basis.mk hli hsp
  have hc : ∀ j, J (c j) = E.jD T (b j : W.DD T) := fun j => by rw [Module.Basis.mk_apply, hψ]
  have hliA : LinearIndependent (LetA O n') c := by
    refine c.linearIndependent.restrict_scalars fun x y h => W'.EE_inj ?_
    simpa [Algebra.smul_def] using h
  have hmem : ∀ y, y ∈ Submodule.span (LetA O n') (Set.range c) ↔ ∃ x ∈ W.N T, E.jD T x = J y := by
    intro y
    rw [Submodule.mem_span_range_iff_exists_fun]
    constructor
    · rintro ⟨a, rfl⟩
      refine ⟨∑ j, θ' (a j) • (b j : W.DD T), Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (b j).2, ?_⟩
      simp only [map_sum, JA, jD_smulA, hθ', hc]
    · rintro ⟨x, hx, hy⟩
      refine ⟨fun j => θ (b.repr ⟨x, hx⟩ j), Jinj ?_⟩
      have h1 := congrArg Subtype.val (b.sum_repr ⟨x, hx⟩)
      rw [← hy]
      conv_rhs => rw [show x = _ from h1.symm]
      simp only [map_sum, JA, hθ, hc, AddSubmonoidClass.coe_finset_sum, SetLike.val_smul, jD_smulA]
  have hψN : ∀ x ∈ W.N T, ψ x ∈ Submodule.span (LetA O n') (Set.range c) :=
    fun x hx => (hmem _).2 ⟨x, hx, (hψ x).symm⟩
  obtain ⟨g', hg'⟩ := W'.resΓ_onto W'.gam
  obtain ⟨g, hg, hge⟩ := hG g'
  have Jγ : ∀ x y, E.jD T x = J y → E.jD T (W.γD T (W.resΓ g) x) = J (W'.γ T' y) := fun x y h => by
    rw [LocWach.γ, ← hg', ← hJ, E'.jD_act, TWact, map_id_comm _ _ _ (T.actT g) hge, hJ, ← h, E.jD_act, hg, TWact]
  have key := h10 (Submodule.span (LetA O n') (Set.range c)) ?_ (isBaseChange_span c hliA) ?_ ?_ ?_ ?_
  · rw [← key]
    ext z
    constructor
    · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
      exact (hmem y).1 hy
    · rintro ⟨x, hx, rfl⟩
      exact ⟨_, ⟨ψ x, hψN x hx, rfl⟩, hψ x⟩
  · refine ⟨r, c, fun j => Submodule.subset_span ⟨j, rfl⟩, fun x hx => ?_⟩
    obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 hx
    refine ⟨a, ha.symm, fun a' ha' => funext ?_⟩
    exact Fintype.linearIndependent_iffₛ.1 hliA a' a (ha'.symm.trans ha.symm)
  · intro y hy
    obtain ⟨x, hx, h⟩ := (hmem y).1 hy
    exact (hmem _).2 ⟨_, W.N_Γ T _ x hx, Jγ x y h⟩
  · intro y hy
    obtain ⟨x, hx, h⟩ := (hmem y).1 hy
    obtain ⟨w, hw, h2⟩ := W.N_π T (W.resΓ g) x hx
    refine ⟨ψ w, hψN w hw, Jinj ?_⟩
    change J ((letπ : LetA O n') • ψ w) = _
    rw [JA, hψ, map_sub, ← h, ← Jγ x y h, ← map_sub, h2, jD_smulA, E.io_π, E'.io_π]
  · intro y hy
    obtain ⟨x, hx, h⟩ := (hmem y).1 hy
    obtain ⟨k, hk⟩ := W.N_φ T x hx
    refine ⟨k, (hmem _).2 ⟨W.Q ^ k • W.φD T x, hk, ?_⟩⟩
    rw [JA, jD_smulA, map_pow, map_pow E'.io, hQ, Jφ, E.jD_φ, h]
  · intro y hy
    obtain ⟨x, hx, h⟩ := (hmem y).1 hy
    obtain ⟨k, hk⟩ := W.N_φinv T x hx
    have h1 : ∀ z ∈ Submodule.span (LetA O n) (W.φD T '' (W.N T : Set (W.DD T))),
        ∃ w ∈ φspan W' T' (Submodule.span (LetA O n') (Set.range c)), J w = E.jD T z := by
      intro z hz
      induction hz using Submodule.span_induction with
      | mem z hz =>
        obtain ⟨u, hu, rfl⟩ := hz
        exact ⟨_, Submodule.subset_span ⟨ψ u, hψN u hu, rfl⟩, by rw [Jφ, hψ, E.jD_φ]⟩
      | zero => exact ⟨0, zero_mem _, by rw [map_zero, map_zero]⟩
      | add z z' _ _ h1 h2 =>
        obtain ⟨w, hw, e1⟩ := h1
        obtain ⟨w', hw', e2⟩ := h2
        exact ⟨w + w', add_mem hw hw', by rw [map_add, map_add, e1, e2]⟩
      | smul a z _ h1 =>
        obtain ⟨w, hw, e1⟩ := h1
        exact ⟨θ a • w, Submodule.smul_mem _ _ hw, by rw [JA, jD_smulA, hθ, e1]⟩
    obtain ⟨w, hw, e1⟩ := h1 (W.Q ^ k • x) hk
    refine ⟨k, (show w = W'.Q ^ k • y from Jinj ?_) ▸ hw⟩
    rw [e1, JA, jD_smulA, map_pow, map_pow E'.io, hQ, h]
end GlobalTheory.NL.BaseField
