-- Prove2me | Definitions.hex_e2.hex_e2.Def_Formalism_LocalRingCardinality_Lemmas
-- name    : Formalism_LocalRingCardinality_Lemmas
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T04:47:39.959047+00:00
-- url     : https://prove2.me/theorems/e2e2d792-0002-4d9e-b12f-b28c8909c91a
-- title:
--   Lemmas
-- statement:
--   Definitions and structural lemmas for Lemmas, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/Lemmas.lean

import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_80.hex_09.Def_Formalism_LocalRingCardinality_DataDIVDefs
import Definitions.hex_d2.hex_71.Def_Formalism_LocalRingCardinality_DataLatDefs
import Definitions.hex_3e.hex_dd.Def_Formalism_LocalRingCardinality_DataKap
import Definitions.hex_24.hex_b6.Def_Formalism_LocalRingCardinality_DataExtra
import Definitions.hex_64.hex_09.Def_Formalism_LocalRingCardinality_DataParams
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_77.hex_9f.Def_Formalism_HarderNarasimhan_HarderNarasimhanProofs_Rerealize
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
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
open Module NumberField
noncomputable section
namespace Formalism.BasicNotions
namespace D7
variable (D : D7)
theorem RRV_finrank : finrank D.what₂.LL D.div.RR.V = D.what₂.Drows := by
  have h1 : finrank D.what₂.LL D.div.RR.V = Fintype.card D.div.RR.ι := finrank_eq_card_basis D.div.RR.b
  have h2 : finrank ℂ D.what₂.EE = Fintype.card D.div.RR.ι :=
    finrank_eq_card_basis (Basis.mk D.jEE_basis.1 (le_of_eq D.jEE_basis.2.symm))
  have h3 : finrank ℂ D.what₂.EE = D.what₂.Drows := by
    simpa using finrank_eq_card_basis D.what₂.onb.toBasis
  omega
variable {D} in

theorem RRFull.rank (h : D.RRFull) : D.div.Drows = D.what₂.Drows := by
  unfold DivData.Drows HLat.rank Formalism.HN.rkK
  rw [h.2, finrank_top]
  exact D.RRV_finrank
end D7
namespace D7
variable (D : D7)
end D7
namespace FBC
open TensorProduct IsLocalRing
section Tower
variable {A K O Kf V W ι : Type*} [CommRing A] [IsDomain A] [Field K] [Algebra A K]
    [IsFractionRing A K] [CommRing O] [Algebra A O] [Field Kf] [Algebra O Kf] [Algebra K Kf]
    [Algebra A Kf] [IsScalarTower A O Kf] [IsScalarTower A K Kf]
    [AddCommGroup V] [Module K V] [Module A V] [IsScalarTower A K V]
    [AddCommGroup W] [Module Kf W] [Module O W] [IsScalarTower O Kf W] [Module K W] [IsScalarTower K Kf W]
    [Module A W] [IsScalarTower A O W] [IsScalarTower A K W] [IsScalarTower A Kf W]
end Tower
section Ext
open IsDedekindDomain
variable {A K : Type*} [CommRing A] [IsDedekindDomain A] [Field K] [Algebra A K] [IsFractionRing A K]
  (w : HeightOneSpectrum A)
  {O Kf : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field Kf] [Algebra O Kf]
  [IsFractionRing O Kf]
  (σ : K →+* Kf) (hσ : ∀ x : K, w.valuation K x ≤ 1 ↔ σ x ∈ Set.range (algebraMap O Kf))
noncomputable def rangeEquiv (O Kf : Type*) [CommRing O] [Field Kf] [Algebra O Kf] [IsFractionRing O Kf] :
    O ≃+* (algebraMap O Kf).range :=
  RingEquiv.ofBijective (algebraMap O Kf).rangeRestrict
    ⟨fun _ _ h => IsFractionRing.injective O Kf (congrArg Subtype.val h), (algebraMap O Kf).rangeRestrict_surjective⟩
include hσ in
theorem mem_range_of_int (a : A) : σ (algebraMap A K a) ∈ (algebraMap O Kf).range :=
  (hσ _).1 (w.valuation_le_one a)
noncomputable def toO : A →+* O :=
  ((rangeEquiv O Kf).symm : (algebraMap O Kf).range →+* O).comp
    ((σ.comp (algebraMap A K)).codRestrict (algebraMap O Kf).range (mem_range_of_int w σ hσ))
end Ext
section Ext2
open IsDedekindDomain IsDiscreteValuationRing
variable {A K : Type*} [CommRing A] [IsDedekindDomain A] [Field K] [Algebra A K] [IsFractionRing A K]
  (w : HeightOneSpectrum A)
  {O Kf : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field Kf] [Algebra O Kf]
  [IsFractionRing O Kf]
  (σ : K →+* Kf) (hσ : ∀ x : K, w.valuation K x ≤ 1 ↔ σ x ∈ Set.range (algebraMap O Kf))
end Ext2
section Ext3
open IsDedekindDomain IsDiscreteValuationRing
variable {A K : Type*} [CommRing A] [IsDedekindDomain A] [Field K] [Algebra A K] [IsFractionRing A K]
  (w : HeightOneSpectrum A)
  {O Kf : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field Kf] [Algebra O Kf]
  [IsFractionRing O Kf]
  (σ : K →+* Kf) (hσ : ∀ x : K, w.valuation K x ≤ 1 ↔ σ x ∈ Set.range (algebraMap O Kf))
end Ext3
section Ext4
open IsDedekindDomain IsDiscreteValuationRing
variable {A K : Type*} [CommRing A] [IsDedekindDomain A] [Field K] [Algebra A K] [IsFractionRing A K]
  (w : HeightOneSpectrum A)
  {O Kf : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field Kf] [Algebra O Kf]
  [IsFractionRing O Kf]
  (σ : K →+* Kf) (hσ : ∀ x : K, w.valuation K x ≤ 1 ↔ σ x ∈ Set.range (algebraMap O Kf))
end Ext4
section Fin
open IsDedekindDomain IsDiscreteValuationRing
variable {A K : Type*} [CommRing A] [IsDedekindDomain A] [Field K] [Algebra A K] [IsFractionRing A K]
  (w : HeightOneSpectrum A)
  {O Kf : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field Kf] [Algebra O Kf]
  [IsFractionRing O Kf]
  (σ : K →+* Kf) (hσ : ∀ x : K, w.valuation K x ≤ 1 ↔ σ x ∈ Set.range (algebraMap O Kf))
end Fin
section Same
open IsDedekindDomain IsDiscreteValuationRing
variable {A K : Type*} [CommRing A] [IsDedekindDomain A] [Field K] [Algebra A K] [IsFractionRing A K]
  (w : HeightOneSpectrum A)
  {O Kf : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field Kf] [Algebra O Kf]
  [IsFractionRing O Kf]
  (σ : K →+* Kf) (hσ : ∀ x : K, w.valuation K x ≤ 1 ↔ σ x ∈ Set.range (algebraMap O Kf))
end Same
end FBC
namespace LatCmp
open Formalism.MainNotions.G IsDedekindDomain IsDiscreteValuationRing
variable {D : D7} (c : LatCmp D)
def cmpN (u : D.what₂.Word) (w : D.what₂.places.Pl)
    (hg : GIdx D.host (D.mem u).A.T (D.what₂.places.resChar w)) : (D.div.Nu u).V →+ (D.gat u w hg).Fn :=
  (c.cmp u w hg).comp (D.nuIn u).toAddMonoidHom
end LatCmp
namespace LatCmp
open Formalism.MainNotions.G IsDedekindDomain IsDiscreteValuationRing
variable {D : D7} (c : LatCmp D)
def NPDesc {L : SizeData₂ D} (X : Inst D L) (Y : LatInst D) (K : Consts) : Prop :=
  ∀ u (w : D.what₂.places.Pl) (hg : GIdx D.host (D.mem u).A.T (D.what₂.places.resChar w)),
    VV X K (aL L) (bL L) (D.what₂.places.resChar w) ≠ ∅ →
    NP X Y K u w hg ≤ Submodule.span (D.gat u w hg).O
      (c.cmp u w hg '' {y | y ∈ (D.fm u).ramSub ∧ c.cmp u w hg y ∈ NP X Y K u w hg})
end LatCmp
namespace D7
end D7
namespace LatCmp
open Formalism.MainNotions.G IsDedekindDomain IsDiscreteValuationRing
variable {D : D7} (c : LatCmp D)
end LatCmp
namespace LatCmp
open Formalism.MainNotions.G IsDedekindDomain IsDiscreteValuationRing
variable {D : D7}
end LatCmp
namespace LatCmp
open Formalism.MainNotions.G IsDedekindDomain IsDiscreteValuationRing
variable {D : D7} (c : LatCmp D)
end LatCmp
namespace D7
variable (D : D7)
end D7
namespace D7
open IsDedekindDomain
variable (D : D7)
end D7
end Formalism.BasicNotions
end


