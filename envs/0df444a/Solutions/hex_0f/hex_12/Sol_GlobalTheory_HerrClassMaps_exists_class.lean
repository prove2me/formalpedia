-- Prove2me | solution 1 for GlobalTheory.HerrClassMaps.exists_class
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T09:35:49.329601+00:00
-- url     : https://prove2.me/submissions/3f472942-c75f-4fe4-81af-5a96658ceb91

import Mathlib
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_b1.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExistsOfLayers
import Definitions.hex_b1.hex_64.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FrobeniusSubOneWittTensorLatticeSurjectiveFixedStatement
import Definitions.hex_58.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsUniqueCocycleStatement
import Definitions.hex_54.hex_83.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsGammaLayerPadicCoordinatesStatement
import Definitions.hex_cd.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsWeakTopologyWittTiltTensorStatement
import Definitions.hex_9f.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsUniqueFits
import Theorems.hex_39.hex_f6.Thm_GlobalTheory_HerrClassMaps_fits_iff
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_dd.hex_d6.Thm_GlobalTheory_BoundedPowerSeriesDisc_evalBounded_C
import Theorems.hex_2a.hex_94.Thm_GlobalTheory_BoundedPowerSeriesDisc_evalBounded_X
import Theorems.hex_9b.hex_ce.Thm_GlobalTheory_HlCoc_sndHom_apply
import Theorems.hex_e0.hex_0a.Thm_GlobalTheory_IsPolynomialFunction_comp
import Theorems.hex_2d.hex_f1.Thm_GlobalTheory_MemLoc_CrisUnique_unique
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
attribute [local simp] GlobalTheory.HlCoc.sndHom_apply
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
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct GlobalTheory.HWL
open GlobalTheory GlobalTheory.HerrClassMaps
variable {l : ℕ} [Fact l.Prime] {G LL O V M : Type} [Group G] [TopologicalSpace G] [Field LL] [CommRing O]
  [Algebra O LL] [AddCommGroup V] [Module LL V] [Module O V] [IsScalarTower O LL V]
  [TopologicalSpace V] [ContinuousAdd V] [ContinuousConstSMul LL V] {ρ : Representation LL G V}
  [AddCommGroup M] [Module O M]
variable [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
  [TopologicalSpace M] [IsTopologicalAddGroup M] [T2Space M]
omit [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
  [TopologicalSpace M] [IsTopologicalAddGroup M] [T2Space M]
namespace GlobalTheory.HerrClassMaps
theorem _root_.solution (L : Formalism.WeaklyAdmissibleFiltrations.Lattice (O := O) ρ) (j : ↥L.T →ₗ[O] M) (a : G → M →ₗ[O] M)
    (lam : G →* Multiplicative ℤ_[l]) (φ : M →ₗ[O] M)
    (hρ : ∀ x, Continuous fun g => ρ g x)
    (ja : ∀ g (t : ↥L.T), a g (j t) = j ⟨ρ g t, L.stable g t t.2⟩)
    (onto : ∀ y, ∃ b, φ b - b = y) (ker : ∀ b, φ b = b → ∃ t, b = j t)
    {Z : Type} [AddCommGroup Z] [Module O Z] (y z : Z →ₗ[O] M)
    (eu : ∀ p b, φ b - b = y p → ∃! c : ↥(latticeCocycles L), Fits L j a lam b (z p) c) :
    ∃ cl : Z →ₗ[O] LatticeCohomology L, ∀ p b c, φ b - b = y p → Fits L j a lam b (z p) c →
      Submodule.Quotient.mk c = cl p := by
  let W : Submodule O (Z × M × ↥(latticeCocycles L)) :=
    { carrier := {w | φ w.2.1 - w.2.1 = y w.1 ∧ Fits L j a lam w.2.1 (z w.1) w.2.2}
      zero_mem' := ⟨by simp, fits_iff.2 fun g => by
        change (_ → j 0 = _) ∧ (_ → j 0 = _)
        simp⟩
      add_mem' := by
        rintro u w ⟨hu, hu'⟩ ⟨hw, hw'⟩
        rw [fits_iff] at hu' hw'
        refine ⟨by simp only [Prod.snd_add, Prod.fst_add, map_add, ← hu, ← hw]; abel, fits_iff.2 fun g => ?_⟩
        have : (⟨_, mem_T (u + w).2.2 g⟩ : ↥L.T) = ⟨_, mem_T u.2.2 g⟩ + ⟨_, mem_T w.2.2 g⟩ := rfl
        rw [this, map_add]
        constructor
        · intro h
          rw [(hu' g).1 h, (hw' g).1 h]
          simp only [Prod.snd_add, Prod.fst_add, map_add]; abel
        · intro h
          rw [(hu' g).2 h, (hw' g).2 h]
          simp only [Prod.snd_add, Prod.fst_add, map_add]; abel
      smul_mem' := by
        rintro r u ⟨hu, hu'⟩
        rw [fits_iff] at hu'
        refine ⟨by simp only [Prod.smul_snd, Prod.smul_fst, map_smul, ← hu, smul_sub], fits_iff.2 fun g => ?_⟩
        have : (⟨_, mem_T (r • u).2.2 g⟩ : ↥L.T) = r • ⟨_, mem_T u.2.2 g⟩ := rfl
        rw [this, map_smul]
        constructor
        · intro h
          rw [(hu' g).1 h]
          simp only [Prod.smul_snd, Prod.smul_fst, map_smul, smul_sub, smul_neg]
        · intro h
          rw [(hu' g).2 h]
          simp only [Prod.smul_snd, Prod.smul_fst, map_smul, smul_sub, smul_neg] }
  let π : ↥W →ₗ[O] Z := (LinearMap.fst O _ _).comp W.subtype
  let κ : ↥W →ₗ[O] LatticeCohomology L := (Submodule.mkQ _).comp
    ((LinearMap.snd O _ _).comp ((LinearMap.snd O _ _).comp W.subtype))
  have πs : Function.Surjective π := by
    intro p
    obtain ⟨b, hb⟩ := onto (y p)
    obtain ⟨c, hc, -⟩ := eu p b hb
    exact ⟨⟨(p, b, c), hb, hc⟩, rfl⟩
  have hk : LinearMap.ker π ≤ LinearMap.ker κ := by
    rintro ⟨⟨p, b, c⟩, hb, hc⟩ hp
    obtain rfl : p = 0 := hp
    change φ b - b = y 0 at hb
    change Fits L j a lam b (z 0) c at hc
    obtain ⟨t, rfl⟩ := ker b (by rw [map_zero, sub_eq_zero] at hb; exact hb)
    have emem : cob ρ (-(t : V)) ∈ latticeCocycles L := by
      refine ⟨⟨?_, fun g h => ?_⟩, fun g _ => ?_⟩
      · refine ((hρ (-(t : V))).add (continuous_const (y := (t : V)))).congr fun g => ?_
        simp [cob]
      · simp [cob]; abel
      · exact L.T.sub_mem (L.stable g _ (L.T.neg_mem t.2)) (L.T.neg_mem t.2)
    have he : Fits L j a lam (j t) (z 0) ⟨_, emem⟩ := by
      intro g u hu
      have : u = -(⟨ρ g t, L.stable g t t.2⟩ - t) := by
        apply Subtype.ext
        rw [hu]; simp [cob]; abel
      rw [this, map_neg, map_sub, ← ja, map_zero, zero_sub]
      exact ⟨fun _ => rfl, fun _ => rfl⟩
    have := (eu 0 _ hb).unique hc he
    subst this
    change Submodule.Quotient.mk _ = 0
    rw [Submodule.Quotient.mk_eq_zero]
    exact ⟨-(t : V), L.T.neg_mem t.2, rfl⟩
  refine ⟨((LinearMap.ker π).liftQ κ hk).comp (π.quotKerEquivOfSurjective πs).symm.toLinearMap, ?_⟩
  intro p b c hb hc
  have : (π.quotKerEquivOfSurjective πs).symm p = Submodule.Quotient.mk ⟨(p, b, c), hb, hc⟩ := by
    rw [LinearEquiv.symm_apply_eq]; rfl
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, this, Submodule.liftQ_apply]
  rfl
end GlobalTheory.HerrClassMaps
