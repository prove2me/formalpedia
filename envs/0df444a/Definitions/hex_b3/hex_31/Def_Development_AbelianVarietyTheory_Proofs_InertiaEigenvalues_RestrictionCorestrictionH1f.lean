-- Prove2me | Definitions.hex_b3.hex_31.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RestrictionCorestrictionH1f
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RestrictionCorestrictionH1f
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-27T18:48:50.210566+00:00
-- url     : https://prove2.me/theorems/b331cf7e-209f-5ce2-94b5-61372afeeb63
-- title:
--   Restriction Corestriction H1f
-- statement:
--   Definitions and structural lemmas for Restriction Corestriction H1f, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/RestrictionCorestrictionH1f.lean

import Mathlib
import Definitions.hex_5f.hex_fc.Def_Formalism_SharpRestriction_LevelLetterCocycles_LiftingTheory
import Definitions.hex_60.hex_6f.Def_Formalism_GaloisCohomology_LocalTateDualityK
import Definitions.hex_43.hex_ff.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__RationalDualityOfAllCoefficients_8c9efc4f333ec483
import Definitions.hex_83.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TransferCocycleFormula
import Definitions.hex_5d.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TransferContinuousOfContinuousOn
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_e6.hex_1f.Thm_GlobalTheory_transfer_cocycle_formula
import Theorems.hex_d5.hex_75.Thm_GlobalTheory_transfer_continuous_of_continuousOn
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
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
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
open Formalism Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations TensorProduct
noncomputable section
namespace GlobalTheory.InducedSectionsSpanStatement
section General
variable {G G' : Type} [Group G] [TopologicalSpace G] [Group G'] [TopologicalSpace G']
    {Qp LL O : Type} [Field Qp] [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL]
def trCochain (ι : G →* G') [Fintype (G' ⧸ ι.range)] (T : LocLat G' Qp LL O) :
    (G → T.V) →ₗ[O] (G' → T.V) where
  toFun f g := ∑ q : G' ⧸ ι.range,
    T.ρ (g • q).out (f (Function.invFun ι ((g • q).out⁻¹ * g * q.out)))
  map_add' f f' := by
    funext g
    simp only [Pi.add_apply, map_add, Finset.sum_add_distrib]
  map_smul' a f := by
    funext g
    simp only [Pi.smul_apply, LinearMap.map_smul_of_tower, RingHom.id_apply, Finset.smul_sum]
theorem trCochain_apply (ι : G →* G') [Fintype (G' ⧸ ι.range)] (T : LocLat G' Qp LL O)
    (f : G → T.V) (g : G') : trCochain ι T f g = ∑ q : G' ⧸ ι.range,
    T.ρ (g • q).out (f (Function.invFun ι ((g • q).out⁻¹ * g * q.out))) := rfl
theorem trCochain_Z1T [IsTopologicalGroup G'] (ι : G →* G') (hι : Continuous ι)
    (he : Topology.IsEmbedding ι) (ho : IsOpen (ι.range : Set G')) [Fintype (G' ⧸ ι.range)]
    (T : LocLat G' Qp LL O) (c : G → T.V) (hc : c ∈ latticeCocycles (LiftingTheory.resLoc ι hι T).L) :
    trCochain ι T c ∈ latticeCocycles T.L := by
  obtain ⟨⟨hcont, hcoc⟩, hT⟩ := hc
  have hj : ∀ g, Function.invFun ι (ι g) = g := Function.leftInverse_invFun he.injective
  haveI : ContinuousSMul LL T.V := IsModuleTopology.toContinuousSMul LL T.V
  haveI : IsTopologicalAddGroup T.V := IsModuleTopology.topologicalAddGroup LL T.V
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · refine GlobalTheory.transfer_continuous_of_continuousOn LL G' T.V T.ρ ι.range ho
      (fun g => IsModuleTopology.continuous_of_linearMap (T.ρ g))
      (fun g => c (Function.invFun ι g)) ?_
    have h1 : (ι.range : Set G') = ι '' Set.univ := by
      rw [Set.image_univ]; rfl
    rw [h1, he.isInducing.continuousOn_image_iff]
    have h2 : ((fun g => c (Function.invFun ι g)) ∘ ι) = c := by
      funext g; simp only [Function.comp_apply, hj]
    rw [h2]
    exact hcont.continuousOn
  · refine (GlobalTheory.transfer_cocycle_formula LL G' T.V T.ρ ι.range).2.1
      (fun g => c (Function.invFun ι g)) ?_
    rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩
    rw [← map_mul, hj, hj, hj]
    exact hcoc a b
  · intro g _
    rw [trCochain_apply]
    exact Submodule.sum_mem _ fun q _ => T.L.stable _ _ (hT _ (Set.mem_univ _))
theorem trCochain_B1T (ι : G →* G') (hι : Continuous ι) (hinj : Function.Injective ι)
    [Fintype (G' ⧸ ι.range)]
    (T : LocLat G' Qp LL O) (c : G → T.V) (hc : c ∈ latticeCoboundaries (LiftingTheory.resLoc ι hι T).L) :
    trCochain ι T c ∈ latticeCoboundaries T.L := by
  obtain ⟨x, hx, rfl⟩ := hc
  have hj : ∀ g, Function.invFun ι (ι g) = g := Function.leftInverse_invFun hinj
  refine ⟨∑ q : G' ⧸ ι.range, T.ρ q.out x,
    Submodule.sum_mem _ fun q _ => T.L.stable _ _ hx, ?_⟩
  funext g
  symm
  refine (GlobalTheory.transfer_cocycle_formula LL G' T.V T.ρ ι.range).2.2.1
    (fun g => T.ρ (ι (Function.invFun ι g)) x - x) x ?_ g
  rintro _ ⟨a, rfl⟩
  rw [hj]
def corH1 [IsTopologicalGroup G'] (ι : G →* G') (hι : Continuous ι)
    (he : Topology.IsEmbedding ι) (ho : IsOpen (ι.range : Set G')) [Fintype (G' ⧸ ι.range)]
    (T : LocLat G' Qp LL O) : LatticeCohomology (LiftingTheory.resLoc ι hι T).L →ₗ[O] LatticeCohomology T.L :=
  Submodule.mapQ _ _
    (((trCochain ι T).comp (latticeCocycles (LiftingTheory.resLoc ι hι T).L).subtype).codRestrict (latticeCocycles T.L)
      (fun c => trCochain_Z1T ι hι he ho T c c.2))
    (by
      intro c hc
      simp only [Submodule.mem_comap, Submodule.subtype_apply] at hc ⊢
      exact trCochain_B1T ι hι he.injective T c hc)
variable {K₀ K K₀' K' : Type} [Field K₀] [Field K] [Field K₀'] [Field K']
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    [Algebra Qp K₀'] [Algebra Qp K'] [Algebra K₀' K'] [IsScalarTower Qp K₀' K']
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    [Algebra K₀' B] [IsScalarTower Qp K₀' B] [Algebra K₀' BdR] [Algebra K' BdR]
    [IsScalarTower Qp K' BdR] [IsScalarTower K₀' K' BdR] [IsScalarTower Qp K₀' BdR]
def repVB (PD' : PeriodData G' Qp K₀' K' B BdR) (T : LocLat G' Qp LL O) :
    Representation LL G' (T.V ⊗[Qp] B) where
  toFun g := actVB PD' T.ρ g
  map_one' := by
    refine AlgebraTensorModule.curry_injective ?_
    ext x b
    simp [actVB]
  map_mul' g h := by
    refine AlgebraTensorModule.curry_injective ?_
    ext x b
    simp [actVB]
end General
open Formalism.BasicNotions.Loc
end GlobalTheory.InducedSectionsSpanStatement
namespace GlobalTheory
open Formalism.BasicNotions.Loc
end GlobalTheory


