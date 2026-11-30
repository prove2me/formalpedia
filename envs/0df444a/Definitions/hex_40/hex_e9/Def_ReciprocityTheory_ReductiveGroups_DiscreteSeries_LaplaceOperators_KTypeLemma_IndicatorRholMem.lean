-- Prove2me | Definitions.hex_40.hex_e9.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_KTypeLemma_IndicatorRholMem
-- name    : ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_KTypeLemma_IndicatorRholMem
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T04:32:14.463118+00:00
-- url     : https://prove2.me/theorems/40e93ec9-e598-4315-bdc7-1cb7ec6adfd5
-- title:
--   Indicator Rhol Mem
-- statement:
--   Definitions and structural lemmas for Indicator Rhol Mem, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/KTypeLemma/IndicatorRholMem.lean

import Definitions.hex_b0.hex_df.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_KTypeLemma_QuotientHighestWeightTensorStandard
import Definitions.hex_19.hex_d2.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_KTypeLemma_TransferStatement
import Definitions.hex_d0.hex_1a.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_KTypeLemma_RightHolRightHolEq
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_47.hex_08.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_LemK_contDiffOn_powerDet
import Theorems.hex_11.hex_54.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_LemK_differentiableAt_of_contDiffOn_omega
import Theorems.hex_07.hex_41.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_LemK_isOpen_positiveOmega
import Theorems.hex_a1.hex_e4.Thm_ReciprocityTheory_Gal_LocalEulerCharAt_restrict
import Theorems.hex_5c.hex_0c.Thm_ReciprocityTheory_Gal_LocalEulerChar_restrict
import Theorems.hex_a4.hex_3e.Thm_ReciprocityTheory_Gal_LocalFinitenessAt_restrict
import Theorems.hex_0f.hex_e4.Thm_ReciprocityTheory_Gal_LocalFiniteness_restrict
import Theorems.hex_90.hex_48.Thm_ReciprocityTheory_Gal_LocalTateDualityAt_restrict
import Theorems.hex_e9.hex_4c.Thm_ReciprocityTheory_Gal_LocalTateDuality_restrict
import Theorems.hex_5d.hex_e8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonalityAt_restrict
import Theorems.hex_16.hex_c8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonality_restrict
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
noncomputable section
open Finset
open scoped ContDiff
namespace ReciprocityTheory.ChartRestriction.DS.Lap.LemK
open ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.S7
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {n : ℕ}
def cOm (n : ℕ) : Submodule ℂ (Matrix (Fin n) (Fin n) ℂ → ℂ) where
  carrier := {F | ContDiffOn ℂ ∞ F (OmegaP n) ∧ ∀ z, z ∉ OmegaP n → F z = 0}
  add_mem' := fun ha hb => ⟨ha.1.add hb.1, fun z hz => by simp [ha.2 z hz, hb.2 z hz]⟩
  zero_mem' := ⟨contDiffOn_const, fun _ _ => rfl⟩
  smul_mem' := fun c F hF => ⟨hF.1.const_smul c, fun z hz => by simp [hF.2 z hz]⟩
theorem mem_cOm {F : Matrix (Fin n) (Fin n) ℂ → ℂ} :
    F ∈ cOm n ↔ ContDiffOn ℂ ∞ F (OmegaP n) ∧ ∀ z, z ∉ OmegaP n → F z = 0 := Iff.rfl
theorem cOm_smooth (F : cOm n) : ContDiffOn ℂ ∞ (F : Matrix (Fin n) (Fin n) ℂ → ℂ) (OmegaP n) :=
  (mem_cOm.1 F.2).1
theorem indicator_rhol_mem (X : Matrix (Fin n) (Fin n) ℂ) (F : cOm n) :
    (OmegaP n).indicator (Rhol X (F : Matrix (Fin n) (Fin n) ℂ → ℂ)) ∈ cOm n := by
  have hF := cOm_smooth F
  have hs : IsOpen (OmegaP n) := isOpen_positiveOmega
  have hd := ((contDiffOn_infty_iff_fderiv_of_isOpen hs).1 hF).2
  have hg : ContDiff ℂ ∞ (fun z : Matrix (Fin n) (Fin n) ℂ => z * X) := by
    have h0 := (LinearMap.toContinuousLinearMap (LinearMap.mulRight ℂ X)).contDiff (n := ∞)
    first
      | exact h0
      | simpa using h0
      | (convert h0 using 1; funext z; rfl)
      | (convert h0 using 1; funext z; simp [LinearMap.mulRight_apply])
  refine mem_cOm.2 ⟨?_, fun z hz => Set.indicator_of_notMem hz _⟩
  refine (hd.clm_apply hg.contDiffOn).congr fun z hz => ?_
  rw [Set.indicator_of_mem hz]
  rfl
def rOm (X : Matrix (Fin n) (Fin n) ℂ) : Module.End ℂ (cOm n) where
  toFun F := ⟨(OmegaP n).indicator (Rhol X (F : Matrix (Fin n) (Fin n) ℂ → ℂ)), indicator_rhol_mem X F⟩
  map_add' F G := by
    apply Subtype.ext
    funext z
    show (OmegaP n).indicator (Rhol X ((F + G : cOm n) : Matrix (Fin n) (Fin n) ℂ → ℂ)) z =
      (OmegaP n).indicator (Rhol X (F : Matrix (Fin n) (Fin n) ℂ → ℂ)) z +
        (OmegaP n).indicator (Rhol X (G : Matrix (Fin n) (Fin n) ℂ → ℂ)) z
    by_cases hz : z ∈ OmegaP n
    · rw [Set.indicator_of_mem hz, Set.indicator_of_mem hz, Set.indicator_of_mem hz]
      show fderiv ℂ ((F : Matrix (Fin n) (Fin n) ℂ → ℂ) + (G : Matrix (Fin n) (Fin n) ℂ → ℂ)) z (z * X) =
        fderiv ℂ (F : Matrix (Fin n) (Fin n) ℂ → ℂ) z (z * X) + fderiv ℂ (G : Matrix (Fin n) (Fin n) ℂ → ℂ) z (z * X)
      erw [((differentiableAt_of_contDiffOn_omega (cOm_smooth F) hz).hasFDerivAt.add
        (differentiableAt_of_contDiffOn_omega (cOm_smooth G) hz).hasFDerivAt).fderiv]
      rfl
    · rw [Set.indicator_of_notMem hz, Set.indicator_of_notMem hz, Set.indicator_of_notMem hz, add_zero]
  map_smul' c F := by
    apply Subtype.ext
    funext z
    show (OmegaP n).indicator (Rhol X ((c • F : cOm n) : Matrix (Fin n) (Fin n) ℂ → ℂ)) z =
      c * (OmegaP n).indicator (Rhol X (F : Matrix (Fin n) (Fin n) ℂ → ℂ)) z
    by_cases hz : z ∈ OmegaP n
    · rw [Set.indicator_of_mem hz, Set.indicator_of_mem hz]
      show fderiv ℂ (c • (F : Matrix (Fin n) (Fin n) ℂ → ℂ)) z (z * X) =
        c * fderiv ℂ (F : Matrix (Fin n) (Fin n) ℂ → ℂ) z (z * X)
      erw [fderiv_const_smul (differentiableAt_of_contDiffOn_omega (cOm_smooth F) hz)]
      rfl
    · rw [Set.indicator_of_notMem hz, Set.indicator_of_notMem hz, mul_zero]
def eOm (a b : Fin n) : Module.End ℂ (cOm n) := rOm (Matrix.single a b 1)
def phiOm (μ : Fin n → ℤ) : cOm n :=
  ⟨(OmegaP n).indicator (PhiP μ), mem_cOm.2 ⟨(contDiffOn_powerDet μ).congr fun _ hz => Set.indicator_of_mem hz _,
    fun _ hz => Set.indicator_of_notMem hz _⟩⟩
def mmSub (μ : Fin n → ℤ) : Submodule ℂ (cOm n) := genSub (eOm (n := n)) (Submodule.span ℂ {phiOm μ})
theorem mmSub_stable (μ : Fin n → ℤ) (a b : Fin n) : ∀ x ∈ mmSub μ, eOm a b x ∈ mmSub μ := by
  intro x hx
  simp only [mmSub, genSub] at hx ⊢
  rw [Submodule.mem_sInf] at hx ⊢
  intro T hT
  exact hT.2 a b x (hx T hT)
theorem phiOm_mem (μ : Fin n → ℤ) : phiOm μ ∈ mmSub μ := by
  simp only [mmSub, genSub]
  rw [Submodule.mem_sInf]
  intro T hT
  exact hT.1 (Submodule.subset_span (Set.mem_singleton _))
abbrev MMT (μ : Fin n → ℤ) : Type := ↥(mmSub μ)
def eMM (μ : Fin n → ℤ) (a b : Fin n) : Module.End ℂ (MMT μ) := (eOm a b).restrict (mmSub_stable μ a b)
def phiMM (μ : Fin n → ℤ) : MMT μ := ⟨phiOm μ, phiOm_mem μ⟩
end ReciprocityTheory.ChartRestriction.DS.Lap.LemK


