-- Prove2me | Definitions.hex_f8.hex_ff.Def_Development_AutomorphicSpectrum_Proofs_NonGaloisProofs_TmulOneMemDcris
-- name    : Development_AutomorphicSpectrum_Proofs_NonGaloisProofs_TmulOneMemDcris
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-03T23:53:08.059789+00:00
-- url     : https://prove2.me/theorems/f8ff0ba8-fc82-56b9-b646-c980cc2d66eb
-- title:
--   Tmul One Mem Dcris
-- statement:
--   Definitions and structural lemmas for Tmul One Mem Dcris, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/NonGaloisProofs/TmulOneMemDcris.lean

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_d3.hex_f9.Def_Formalism_SharpRestriction_LevelLetterCocycles_ChainRows
import Definitions.hex_6b.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BlochKatoRightExact
import Definitions.hex_c8.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsComponentEquiv
import Definitions.hex_b3.hex_92.Def_Development_AutomorphicSpectrum_Proofs_NonGaloisProofs_LinearRelationExactSequenceDimStatement
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_dd.hex_d6.Thm_GlobalTheory_BoundedPowerSeriesDisc_evalBounded_C
import Theorems.hex_2a.hex_94.Thm_GlobalTheory_BoundedPowerSeriesDisc_evalBounded_X
import Theorems.hex_51.hex_8c.Thm_GlobalTheory_CobCrisLift_tmul_mem
import Theorems.hex_8f.hex_b4.Thm_GlobalTheory_DRFil_actVdR_tmul
import Theorems.hex_ee.hex_50.Thm_GlobalTheory_DeRhamCompare_co_tmul
import Theorems.hex_a9.hex_dd.Thm_P2M_GlobalTheory_CobCrisLift_sub___mem_Dcris_8d7caa22c659
import Theorems.hex_a0.hex_79.Thm_P2M_GlobalTheory_DRFil__V_mem_DdR_4a0c80958f6e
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
import Theorems.hex_87.hex_ea.Thm_Reformulated_AutPerF_PFlat_coe_smul
import Theorems.hex_b4.hex_18.Thm_Reformulated_AutPerF_PFlat_div_self
import Theorems.hex_e4.hex_d8.Thm_Reformulated_AutPerF_PFlat_twist_div
import Theorems.hex_e5.hex_ba.Thm_Reformulated_AutPerF_PFlat_twist_div_self
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_e3.hex_90.Thm_Reformulated_AutPerF_tateModule_coe_smul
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
attribute [local simp] GlobalTheory.DRFil.actVdR_tmul
attribute [local simp] GlobalTheory.DeRhamCompare.co_tmul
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
noncomputable section
open NumberField IsDedekindDomain Formalism Formalism.ConjugateSelfDual Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations Module
open TensorProduct
namespace GlobalTheory.CompanionTheory.BKDim
section Generic
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    (PD : PeriodData G Qp K₀ K B BdR) {LL : Type} [Field LL] [Algebra Qp LL]
    {V : Type} [AddCommGroup V] [Module LL V] [Module Qp V] [IsScalarTower Qp LL V]
    (ρ : Representation LL G V)
theorem actVB_tmul_one (g : G) (v : V) :
    actVB PD ρ g (v ⊗ₜ[Qp] (1 : B)) = ρ g v ⊗ₜ[Qp] (1 : B) := by
  simp [actVB]
theorem actVdR_tmul_one (g : G) (v : V) :
    actVdR PD ρ g (v ⊗ₜ[Qp] (1 : BdR)) = ρ g v ⊗ₜ[Qp] (1 : BdR) := by
  simp [actVdR]
theorem mem_H0V_iff {v : V} : v ∈ H0V ρ ↔ ∀ g, ρ g v = v := by
  simp [H0V, Submodule.mem_iInf, sub_eq_zero]
theorem mem_Dcris_iff {x : V ⊗[Qp] B} : x ∈ Dcris PD ρ ↔ ∀ g, actVB PD ρ g x = x := by
  simp [Dcris, Submodule.mem_iInf, sub_eq_zero]
theorem mem_DdR_iff {x : V ⊗[Qp] BdR} : x ∈ DdR PD ρ ↔ ∀ g, actVdR PD ρ g x = x := by
  simp [DdR, Submodule.mem_iInf, sub_eq_zero]
theorem tmul_one_mem_Dcris {v : V} (hv : v ∈ H0V ρ) : v ⊗ₜ[Qp] (1 : B) ∈ Dcris PD ρ :=
  (mem_Dcris_iff PD ρ).2 fun g => by rw [actVB_tmul_one, (mem_H0V_iff ρ).1 hv g]
theorem tmul_one_mem_DdR {v : V} (hv : v ∈ H0V ρ) : v ⊗ₜ[Qp] (1 : BdR) ∈ DdR PD ρ :=
  (mem_DdR_iff PD ρ).2 fun g => by rw [actVdR_tmul_one, (mem_H0V_iff ρ).1 hv g]
theorem tmul_one_mem_FilV (v : V) : v ⊗ₜ[Qp] (1 : BdR) ∈ FilV PD (LL := LL) (V := V) 0 :=
  GlobalTheory.CobCrisLift.tmul_mem PD v PD.one_mem
theorem sub_φVB_mem_Dcris {x : V ⊗[Qp] B} (hx : x ∈ Dcris PD ρ) :
    x - φVB PD (LL := LL) (V := V) x ∈ Dcris PD ρ :=
  GlobalTheory.CobCrisLift.sub_φ_mem_Dcris PD ρ 0 x fun g => by
    rw [(mem_Dcris_iff PD ρ).1 hx g]; simp
def aMap : ↥(H0V ρ) →ₗ[LL]
    ↥(Dcris PD ρ) × ↥(DdR PD ρ ⊓ FilV PD (LL := LL) (V := V) 0) where
  toFun v := (⟨(v : V) ⊗ₜ[Qp] (1 : B), tmul_one_mem_Dcris PD ρ v.2⟩,
    ⟨(v : V) ⊗ₜ[Qp] (1 : BdR), tmul_one_mem_DdR PD ρ v.2, tmul_one_mem_FilV PD (v : V)⟩)
  map_add' u v := by
    ext <;> simp [add_tmul]
  map_smul' c v := by
    ext <;> simp [smul_tmul']
def bMap : (↥(Dcris PD ρ) × ↥(DdR PD ρ ⊓ FilV PD (LL := LL) (V := V) 0)) →ₗ[LL]
    ↥(Dcris PD ρ) × ↥(DdR PD ρ) where
  toFun p := (⟨(p.1 : V ⊗[Qp] B) - φVB PD (LL := LL) (V := V) p.1, sub_φVB_mem_Dcris PD ρ p.1.2⟩,
    ⟨ιV PD (LL := LL) (V := V) p.1 - p.2, Submodule.sub_mem _ (GlobalTheory.DRFil.ιV_mem_DdR PD ρ p.1.2) p.2.2.1⟩)
  map_add' p q := by
    ext
    · simp only [Prod.fst_add, Submodule.coe_add, map_add]; abel
    · simp only [Prod.fst_add, Prod.snd_add, Submodule.coe_add, map_add]; abel
  map_smul' c p := by
    ext
    · simp [smul_sub]
    · simp [smul_sub]
variable [TopologicalSpace V] [ContinuousAdd V] [ContinuousConstSMul LL V]
def relR : Submodule LL ((↥(Dcris PD ρ) × ↥(DdR PD ρ)) × FiniteCohomology PD ρ) where
  carrier := {p | ∃ (x : V ⊗[Qp] B) (y : V ⊗[Qp] BdR) (c : ↥(finiteCocycles PD ρ)),
    y ∈ FilV PD (LL := LL) (V := V) 0 ∧ x - φVB PD (LL := LL) (V := V) x = p.1.1 ∧
    ιV PD (LL := LL) (V := V) x - y = p.1.2 ∧
    (∀ g, (c : G → V) g ⊗ₜ[Qp] (1 : B) = actVB PD ρ g x - x) ∧
    Submodule.Quotient.mk c = p.2}
  add_mem' := by
    rintro p q ⟨x, y, c, hy, h1, h2, h3, h4⟩ ⟨x', y', c', hy', h1', h2', h3', h4'⟩
    refine ⟨x + x', y + y', c + c', add_mem hy hy', ?_, ?_, fun g => ?_, ?_⟩
    · simp only [Prod.fst_add, Submodule.coe_add, map_add, ← h1, ← h1']; abel
    · simp only [Prod.fst_add, Prod.snd_add, Submodule.coe_add, map_add, ← h2, ← h2']; abel
    · simp only [Submodule.coe_add, Pi.add_apply, add_tmul, h3, h3', map_add]; abel
    · simp only [Prod.snd_add, ← h4, ← h4']; rfl
  zero_mem' := ⟨0, 0, 0, zero_mem _, by simp, by simp, by simp, rfl⟩
  smul_mem' := by
    rintro t p ⟨x, y, c, hy, h1, h2, h3, h4⟩
    refine ⟨t • x, t • y, t • c, Submodule.smul_mem _ t hy, ?_, ?_, fun g => ?_, ?_⟩
    · simp only [Prod.smul_fst, Submodule.coe_smul, map_smul, ← h1, smul_sub]
    · simp only [Prod.smul_fst, Prod.smul_snd, Submodule.coe_smul, map_smul, ← h2, smul_sub]
    · simp only [Submodule.coe_smul, Pi.smul_apply, map_smul, ← smul_sub, ← h3]; rfl
    · simp only [Prod.smul_snd, ← h4]; rfl
end Generic
end GlobalTheory.CompanionTheory.BKDim


