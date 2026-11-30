-- Prove2me | Definitions.hex_06.hex_fe.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_KeyPropositionOfComponents
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_KeyPropositionOfComponents
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-30T16:02:03.421323+00:00
-- url     : https://prove2.me/theorems/06fe0053-349b-5032-a81f-354e3f971171
-- title:
--   Key Proposition Of Components
-- statement:
--   Definitions and structural lemmas for Key Proposition Of Components, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/KeyPropositionOfComponents.lean

import Mathlib
import Definitions.hex_b8.hex_74.Def_Development_WeilBound_RepresentationTheoryGL_DiscreteSeries_DiscreteSeriesCovers_EquivariantSections_EquivSection
import Definitions.hex_36.hex_9d.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_InfChar
import Definitions.hex_bb.hex_d4.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_CasimirCoefficients_KFacts
import Definitions.hex_ab.hex_f3.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_RregRep
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_2c.hex_79.Thm_ReciprocityTheory_ChartRestriction_DS_IsSmoothVecU_add
import Theorems.hex_36.hex_fa.Thm_ReciprocityTheory_ChartRestriction_DS_icx_eword_add_smul
import Theorems.hex_ef.hex_b7.Thm_ReciprocityTheory_ChartRestriction_DS_icx_eword_zero
import Theorems.hex_3a.hex_5f.Thm_ReciprocityTheory_ChartRestriction_DS_toL2_add_smooth
import Theorems.hex_66.hex_d4.Thm_ReciprocityTheory_ChartRestriction_DS_toL2_congr_of_forall_inUJ_eq
import Theorems.hex_8c.hex_99.Thm_ReciprocityTheory_ChartRestriction_DS_toL2_smul_smooth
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
open Finset MeasureTheory Matrix
namespace GlobalTheory.CompanionTheory.KeyAsm
open ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.S7 PositivityTheory.RgDs PositivityTheory.RgDs.K
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {n : ℕ}
section Abstract
end Abstract
section Hol
theorem continuous_lead (i : ℕ) : Continuous (lead i : Matrix (Fin n) (Fin n) ℂ → ℂ) := by
  unfold lead
  by_cases h : i ≤ n
  · simp only [dif_pos h]
    exact (continuous_id.matrix_submatrix _ _).matrix_det
  · simp only [dif_neg h]
    exact continuous_const
theorem isOpen_OmegaSet (n : ℕ) : IsOpen (OmegaSet n) := by
  have e : OmegaSet n = ⋂ i : Fin n, {z | lead ((i : ℕ) + 1) z ≠ 0} := by
    ext z
    simp [OmegaSet]
  rw [e]
  exact isOpen_iInter_of_finite fun i => isOpen_ne_fun (continuous_lead _) continuous_const
theorem differentiableAt_of_mem_OmF {F : Matrix (Fin n) (Fin n) ℂ → ℂ} (hF : F ∈ OmF n)
    {z : Matrix (Fin n) (Fin n) ℂ} (hz : z ∈ OmegaSet n) : DifferentiableAt ℂ F z :=
  (hF.1.differentiableOn (by simp)).differentiableAt ((isOpen_OmegaSet n).mem_nhds hz)
theorem lop_add (Y : Matrix (Fin n) (Fin n) ℂ) {F G : Matrix (Fin n) (Fin n) ℂ → ℂ} (hF : F ∈ OmF n)
    (hG : G ∈ OmF n) : lop Y (F + G) = lop Y F + lop Y G := by
  funext z
  by_cases hz : z ∈ OmegaSet n
  · simp only [lop, if_pos hz, Pi.add_apply]
    have e : fderiv ℂ (F + G) z = fderiv ℂ F z + fderiv ℂ G z :=
      ((differentiableAt_of_mem_OmF hF hz).hasFDerivAt.add
        (differentiableAt_of_mem_OmF hG hz).hasFDerivAt).fderiv
    rw [e]
    simp only [ContinuousLinearMap.add_apply]
    ring
  · simp [lop, if_neg hz]
theorem lop_smul (Y : Matrix (Fin n) (Fin n) ℂ) (c : ℂ) {F : Matrix (Fin n) (Fin n) ℂ → ℂ} (hF : F ∈ OmF n) :
    lop Y (c • F) = c • lop Y F := by
  funext z
  by_cases hz : z ∈ OmegaSet n
  · simp only [lop, if_pos hz, Pi.smul_apply]
    have e : fderiv ℂ (c • F) z = c • fderiv ℂ F z :=
      ((differentiableAt_of_mem_OmF hF hz).hasFDerivAt.const_smul c).fderiv
    rw [e]
    simp
  · simp [lop, if_neg hz]
def lopL (h1 : ∀ (Y : Matrix (Fin n) (Fin n) ℂ) (F : Matrix (Fin n) (Fin n) ℂ → ℂ), F ∈ OmF n → lop Y F ∈ OmF n)
    (Y : Matrix (Fin n) (Fin n) ℂ) : Module.End ℂ (OmF n) where
  toFun F := ⟨lop Y F, h1 Y F F.2⟩
  map_add' F G := Subtype.ext (lop_add Y F.2 G.2)
  map_smul' c F := Subtype.ext (lop_smul Y c F.2)
end Hol
section Act
variable {ε : Fin n → Bool} {lam : Fin n → ℝ} {T : KType ε (lowK ε lam)}
  {Ψ : Matrix (Fin n) (Fin n) ℂ → (T.V →L[ℂ] T.V)}
theorem actF_add_smul (hP : IsPsiFor ε lam T Ψ) {m : ℕ} (a a' : AS T m) (c : ℂ)
    {g : Matrix (Fin n) (Fin n) ℂ} (hg : inUJ ε g) :
    actF T Ψ (a + c • a') g = actF T Ψ a g + c * actF T Ψ a' g := by
  simp only [actF, Finset.sum_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  have e : (fun g => inner ℂ T.w (Ψ g ((a + c • a') x))) =
      fun g => jfun Ψ T.w (a x) g + c * jfun Ψ T.w (a' x) g := by
    funext g
    simp [jfun, inner_add_right, inner_smul_right]
  rw [e]
  exact icx_eword_add_smul (datumFunction_isSmoothL2 hP T.w (a x)).1 (datumFunction_isSmoothL2 hP T.w (a' x)).1 c _ g hg
theorem actF_zero {m : ℕ} : actF T Ψ (0 : AS T m) = 0 := by
  funext g
  simp only [actF, Finset.sum_apply]
  refine Finset.sum_eq_zero fun x _ => ?_
  have e : (fun g => inner ℂ T.w (Ψ g ((0 : AS T m) x))) = fun _ => (0 : ℂ) := by
    funext g
    simp
  rw [e, icx_eword_zero]
theorem actF_memLp (hP : IsPsiFor ε lam T Ψ) {m : ℕ} (a : AS T m) :
    MemLp (fun g : Formalism.REAL.UJ ε => actF T Ψ a (Formalism.MainNotions.S.umat g)) 2 (Formalism.REAL.muG ε) := by
  simp only [actF, Finset.sum_apply]
  exact memLp_finsetSum _ fun x _ => (datumFunction_isSmoothL2 hP T.w (a x)).2 (ofW x)
def actLin (hP : IsPsiFor ε lam T Ψ) (m : ℕ) : AS T m →ₗ[ℂ] L2 ε where
  toFun := actL T Ψ
  map_add' a a' := by
    have e : toL2 ε (actF T Ψ (a + a')) = toL2 ε (actF T Ψ a + actF T Ψ a') :=
      toL2_congr_of_forall_inUJ_eq fun g hg => by
        have h := actF_add_smul hP a a' 1 hg
        simpa using h
    exact e.trans (toL2_add_smooth ε (actF_memLp hP a) (actF_memLp hP a'))
  map_smul' c a := by
    have e : toL2 ε (actF T Ψ (c • a)) = toL2 ε (c • actF T Ψ a) :=
      toL2_congr_of_forall_inUJ_eq fun g hg => by
        have h := actF_add_smul hP 0 a c hg
        simpa [actF_zero] using h
    exact e.trans (toL2_smul_smooth ε c _)
def betaLin {Λ : Fin n → ℝ} (T : KType ε Λ) (μ : Fin n → ℤ) (m : ℕ) :
    AS T m →ₗ[ℂ] (Matrix (Fin n) (Fin n) ℂ → ℂ) where
  toFun := betaF T μ
  map_add' a a' := by
    simp only [betaF, Pi.add_apply, inner_add_right, add_smul, Finset.sum_add_distrib]
  map_smul' c a := by
    simp [betaF, inner_smul_right, Finset.smul_sum, mul_smul]
end Act
section Sub
variable {ε : Fin n → Bool}
def sigS (S : Submodule ℂ (L2 ε)) (hK : Formalism.MainNotions.S.IsKStableOn ε (rreg ε) S) (k : KG ε) : S →L[ℂ] S :=
  ((rreg ε (toMK k)).comp S.subtypeL).codRestrict S fun x => hK _ k.2 x x.2
variable {lam : Fin n → ℝ} {T : KType ε (lowK ε lam)} {Ψ : Matrix (Fin n) (Fin n) ℂ → (T.V →L[ℂ] T.V)}
end Sub
end GlobalTheory.CompanionTheory.KeyAsm


