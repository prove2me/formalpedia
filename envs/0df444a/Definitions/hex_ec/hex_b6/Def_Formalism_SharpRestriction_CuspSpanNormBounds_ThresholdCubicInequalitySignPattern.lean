-- Prove2me | Definitions.hex_ec.hex_b6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_ThresholdCubicInequalitySignPattern
-- name    : Formalism_SharpRestriction_CuspSpanNormBounds_ThresholdCubicInequalitySignPattern
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T11:48:23.599682+00:00
-- url     : https://prove2.me/theorems/ecb612fa-02f7-5867-ba56-d8a7f686a275
-- title:
--   Threshold Cubic Inequality Sign Pattern
-- statement:
--   Definitions and structural lemmas for Threshold Cubic Inequality Sign Pattern, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/ThresholdCubicInequalitySignPattern.lean

import Definitions.hex_46.hex_ee.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RadialChainStatements
import Definitions.hex_5c.hex_c2.Def_Formalism_SharpRestriction_CuspSpanNormBounds_ThinScalesBound
import Definitions.hex_cd.hex_60.Def_Formalism_SharpRestriction_CuspSpanNormBounds_ChainLength
import Definitions.hex_51.hex_34.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LocalBesselAndTopKernel
import Definitions.hex_e3.hex_3a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_AuxiliaryNormPrimes
import Definitions.hex_93.hex_c8.Def_Formalism_SharpRestriction_CuspSpanNormBounds_MassAndBranchingHypotheses
import Definitions.hex_ff.hex_4d.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NonGenericAndKTwoTheorems
import Definitions.hex_2d.hex_13.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LatticeIndexAndWeightTheory
import Definitions.hex_9e.hex_a8.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UniformConstantsAndStatements
import Definitions.hex_c4.hex_28.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PlaceDegreeData
import Definitions.hex_c4.hex_d9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_OnePlaceEstimates
import Definitions.hex_5e.hex_3c.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleySignature
import Definitions.hex_c2.hex_5d.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusProjectedBounds
import Definitions.hex_16.hex_cc.Def_Formalism_SharpRestriction_CuspSpanNormBounds_AdmissibleBoundsFromSource
import Definitions.hex_5d.hex_0b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PExtra
import Definitions.hex_b4.hex_d0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_SBridge
import Definitions.hex_60.hex_b2.Def_Formalism_YangianSpanCharacter_YangianRelationFirst
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_23.hex_0b.Def_Formalism_FormalDegreeBessel_FinalDS
import Definitions.hex_35.hex_35.Def_Formalism_FormalDegreeBessel_FinalIO
import Definitions.hex_5b.hex_a9.Def_Formalism_RealPlaceAnalysis_FinalF
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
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
namespace Formalism.MainNotions
open Formalism.BasicNotions Formalism.MainNotions.S NumberField IsDedekindDomain
attribute [local instance] Formalism.BasicNotions.Host.cmStar
theorem ranks_all_lemma (R : Formalism.BasicNotions.Ranks) : (∃ j, R.m = j + j) ∧ 2 ≤ R.m ∧ R.m + 3 ≤ R.k := by
  obtain ⟨_, k, m, t, _, hm, _, h2, h3, _, _, _, _, _⟩ := R
  exact ⟨hm, h2, h3⟩
def Sizes3b (D : D7) (A : ℝ) : Prop :=
  (∀ u u' : D.what₂.Word, Tr D u / Tr D u' ≤ A) ∧
  ∀ (u u' : D.what₂.Word) (τ : D.what₂.Tau), vand (uS D u' τ) ≤ A ^ D.R.k * vand (uS D u τ)
theorem two_rS_add_two (D : D7) : 2 * D.R.rS + 2 = D.R.m := by
  obtain ⟨⟨j, hj⟩, h2, h3⟩ := ranks_all_lemma D.R
  show 2 * (D.R.m / 2 - 1) + 2 = D.R.m
  omega
def v48 (D : D7) (τ : D.what₂.Tau) : Fin (D.R.k - 1) → ℝ := fun i => ((D.hc τ).v i : ℝ)
def b48 (D : D7) (τ : D.what₂.Tau) : Fin (2 * D.R.rS + 2) → ℝ :=
  fun j => ((D.hc τ).b (Fin.cast (two_rS_add_two D) j) : ℝ)
section Size
open Formalism.MainNotions.S.Bridge Formalism.MainNotions.S.ThB MeasureTheory
open scoped ENNReal
def SizeRange (D : D7) (large₂ : SizeData₂ D) (C' Cl Cg cb Cu cT CT C0 Cs Cq0 Cr cq Cq : ℝ) : Prop :=
  Cnt.Hyp0 D large₂ C' Cl Cg cb Cu cT CT C0 → ∀ (τ : D.what₂.Tau) (u : D.what₂.Word) (bv : ℝ), NonGenericAndKTwoTheorems.CloudNodeShape D τ Cq bv →
    Cs * ((2 * D.R.rS + D.R.k + 1 : ℕ) : ℝ) ^ 7 ≤ bv ∧ ShapeS (uS D u τ) (lamD D τ) bv ∧
    ∀ q : ℕ, (D.R.m : ℝ) * q ≤ NonGenericAndKTwoTheorems.q0 D τ cq Cq → (D.R.m : ℝ) * q ≤ bv / (Cq * (D.R.r : ℝ) ^ 4) →
      l1 (lamD D τ) (lamD D τ) + (((2 * D.R.rS + 2) * q : ℕ) : ℝ) ≤
          ThB.q0 Cq0 (2 * D.R.rS + 2) (epsSH D.R) (uS D u τ) (lamD D τ) ∧
        (((2 * D.R.rS + 2) * q + 0 : ℕ) : ℝ) ≤ bv / (Cr * ((2 * D.R.rS + D.R.k + 1 : ℕ) : ℝ) ^ 4)
def TFrame0 (D : D7) (large₂ : SizeData₂ D) (C' Cl Cg cb Cu cT CT C0 : ℝ) : Prop :=
  Cnt.Hyp0 D large₂ C' Cl Cg cb Cu cT CT C0 → ∀ w, 1 ≤ Tr D w * kaS D ^ (2 * D.R.rS)
end Size
section SizeRangeProof
open Formalism.MainNotions.S.ThB
end SizeRangeProof
section SizeFam
open Formalism.MainNotions.S.Bridge Formalism.MainNotions.S.ThB
variable {eps : ℝ} (Fm : Formalism.MainNotions.FamP eps)
end SizeFam
section Family
variable {eps : ℝ} (Fm : Formalism.MainNotions.FamP eps)
end Family
section Assembly
variable {eps : ℝ} (Fm : Formalism.MainNotions.FamP eps)
def Sizes3bF : Prop := ∀ C0 Cg cb Cu cT CT : ℝ, ∃ A : ℝ, 1 ≤ A ∧
  OwnEv Fm fun C' Cl x i => PX.H0 (Fm.D x i) (Fm.L x i) C0 C' Cl Cg cb Cu cT CT → Sizes3b (Fm.D x i) A
end Assembly
section Assembly2
variable {eps : ℝ} (Fm : Formalism.MainNotions.FamP eps)
end Assembly2
section All
variable {eps : ℝ} (Fm : Formalism.MainNotions.FamP eps)
end All
end Formalism.MainNotions
section S8c
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.CayleySignature
namespace Formalism.MainNotions.ConjugationAmplitude
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (X : ThetaX D)
theorem conjAF_zero (V : HSp D) : X.conjAF V 0 = 0 := by
  have := X.conjAF_smul V 0 0
  simpa using this
def dvSub (P : TPar D) (j : ℕ) : Submodule ℂ (X.AF (X.Ys P.t j)) where
  carrier := {F | F ∈ X.cusp _ ∧ IsDv X P j F}
  add_mem' := by
    rintro a b ⟨ha, ha'⟩ ⟨hb, hb'⟩
    refine ⟨add_mem ha hb, ?_⟩
    unfold IsDv at *
    rw [X.conjAF_add]
    exact add_mem ha' hb'
  zero_mem' := by
    refine ⟨zero_mem _, ?_⟩
    unfold IsDv
    rw [conjAF_zero]
    exact zero_mem _
  smul_mem' := by
    rintro c a ⟨ha, ha'⟩
    refine ⟨Submodule.smul_mem _ c ha, ?_⟩
    unfold IsDv at *
    rw [X.conjAF_smul]
    exact Submodule.smul_mem _ _ ha'
def Q (P : TPar D) (μ : ℕ → X.Chr) (π : ∀ j : ℕ, Submodule ℂ (X.AF (X.Xs P.t j))) (j : ℕ) : Prop :=
  ∃ (F : ∀ j : ℕ, X.cusp (X.Ys P.t j)) (Φ : ∀ j : ℕ, X.Sch (X.Ys P.t (j + 1)) (X.Ys P.t j)),
    IsDv X P D.R.m (F D.R.m : X.AF (X.Ys P.t D.R.m)) ∧
    (∀ i : ℕ, j ≤ i → i < D.R.m → Φ i ∈ X.fact _ _ ∧ Φ i ∈ X.kfin _ _ ∧
      ((F i : X.cusp (X.Ys P.t i)) : X.AF (X.Ys P.t i)) = vth X P.t μ i (Φ i) (F (i + 1)) ∧
      IsDv X P i (F i : X.AF (X.Ys P.t i))) ∧
    IsDv X P j (F j : X.AF (X.Ys P.t j)) ∧ ∃ φ ∈ π j, PerNZ X P.t j φ (F j)
end Formalism.MainNotions.ConjugationAmplitude
end S8c


