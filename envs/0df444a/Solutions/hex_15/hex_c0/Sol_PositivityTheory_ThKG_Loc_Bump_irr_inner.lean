-- Prove2me | solution 1 for PositivityTheory.ThKG.Loc.Bump.irr_inner
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T13:42:50.669142+00:00
-- url     : https://prove2.me/submissions/167bdfe3-23cc-44a7-9699-4b2aa6637bda

import Definitions.hex_53.hex_79.Def_Development_WeilBound_ThetaLifts_LocalTheory_ArchimedeanBumps_ExistsDensity
import Definitions.hex_10.hex_db.Def_Development_WeilBound_ThetaLifts_SchwartzMoments_DenseC
import Definitions.hex_34.hex_6d.Def_Development_AutomorphicSpectrum_Proofs_MembershipProofs_ThetaDistributionNonzeroAdmissible
import Definitions.hex_c4.hex_23.Def_Development_WeilBound_ThetaLifts_LocalTheory_ArchimedeanBumps_DictIrr
import Theorems.hex_0e.hex_60.Thm_PositivityTheory_ThKG_Loc_Bump_kill_mul
import Theorems.hex_00.hex_9b.Thm_GroundTheory_Global_IdeleGroup_coe_finiteEmbedding
import Theorems.hex_16.hex_4a.Thm_GroundTheory_Global_IdeleGroup_coe_finiteProj
import Theorems.hex_04.hex_92.Thm_GroundTheory_Global_IdeleGroup_coe_finiteProj_diagonal
import Theorems.hex_4e.hex_63.Thm_GroundTheory_Global_IdeleGroup_coe_infiniteEmbedding
import Theorems.hex_f3.hex_08.Thm_GroundTheory_Global_IdeleGroup_coe_infiniteProj
import Theorems.hex_cb.hex_99.Thm_GroundTheory_Global_IdeleGroup_coe_infiniteProj_diagonal
import Theorems.hex_a4.hex_30.Thm_GroundTheory_Global_IdeleGroup_finiteAdeleSingle_apply_self
import Theorems.hex_01.hex_52.Thm_GroundTheory_Global_IdeleGroup_finiteProj_finiteEmbedding
import Theorems.hex_75.hex_53.Thm_GroundTheory_Global_IdeleGroup_finiteUnitsEquiv_apply
import Theorems.hex_c6.hex_e8.Thm_GroundTheory_Global_IdeleGroup_infiniteProj_infiniteEmbedding
import Theorems.hex_df.hex_db.Thm_GroundTheory_Global_IdeleGroup_prodRestrictedEquiv_apply_fst
import Theorems.hex_13.hex_87.Thm_GroundTheory_Global_IdeleGroup_prodRestrictedEquiv_apply_snd
import Theorems.hex_58.hex_1c.Thm_GroundTheory_Global_RestrictedProduct_continuousUnitsEquiv_apply
import Theorems.hex_f8.hex_84.Thm_GroundTheory_Global_adeleRing_mul_fst
import Theorems.hex_18.hex_00.Thm_GroundTheory_Global_adeleRing_mul_snd
import Theorems.hex_e2.hex_48.Thm_GroundTheory_Global_finiteAdeleInr_fst
import Theorems.hex_ad.hex_96.Thm_GroundTheory_Global_finiteAdeleInr_snd
import Theorems.hex_05.hex_c8.Thm_GroundTheory_Global_finiteAdeleSingleAdd_apply_self
import Theorems.hex_f4.hex_5f.Thm_GroundTheory_Global_infiniteAdeleInl_fst
import Theorems.hex_d3.hex_d5.Thm_GroundTheory_Global_infiniteAdeleInl_snd
import Theorems.hex_73.hex_db.Thm_GroundTheory_Global_infinitePlaceIncl_snd
import Theorems.hex_62.hex_08.Thm_GroundTheory_Global_residueFieldEquiv_mk
import Theorems.hex_ab.hex_d0.Thm_PositivityTheory_ThKOwn_dense_compactSupport
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_finiteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_finiteProj
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_finiteProj_diagonal
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_infiniteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_infiniteProj
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_infiniteProj_diagonal
attribute [local simp] GroundTheory.Global.IdeleGroup.finiteAdeleSingle_apply_self
attribute [local simp] GroundTheory.Global.IdeleGroup.finiteProj_finiteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.finiteUnitsEquiv_apply
attribute [local simp] GroundTheory.Global.IdeleGroup.infiniteProj_infiniteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.prodRestrictedEquiv_apply_fst
attribute [local simp] GroundTheory.Global.IdeleGroup.prodRestrictedEquiv_apply_snd
attribute [local simp] GroundTheory.Global.RestrictedProduct.continuousUnitsEquiv_apply
attribute [local simp] GroundTheory.Global.adeleRing_mul_fst
attribute [local simp] GroundTheory.Global.adeleRing_mul_snd
attribute [local simp] GroundTheory.Global.finiteAdeleInr_fst
attribute [local simp] GroundTheory.Global.finiteAdeleInr_snd
attribute [local simp] GroundTheory.Global.finiteAdeleSingleAdd_apply_self
attribute [local simp] GroundTheory.Global.infiniteAdeleInl_fst
attribute [local simp] GroundTheory.Global.infiniteAdeleInl_snd
attribute [local simp] GroundTheory.Global.infinitePlaceIncl_snd
attribute [local simp] GroundTheory.Global.residueFieldEquiv_mk



set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThKG PositivityTheory.ThKG.Loc PositivityTheory.ThKG.Loc.Bump
open MeasureTheory Filter Topology Set
open scoped SchwartzMap RealInnerProductSpace ContDiff
variable {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
namespace PositivityTheory.ThKG.Loc.Bump
theorem _root_.solution (hS : WeakInt) (l : 𝓢(X, ℂ) →L[ℂ] ℂ) (g : 𝓢(X, ℂ)) (hg : g ≠ 0)
    (h : ∀ L a, l (SchwartzMap.smulLeftCLM ℂ (ex L) (SchwartzMap.compSubConstCLM ℂ a g)) = 0) : l = 0 := by
  classical
  obtain ⟨y, hy⟩ : ∃ y, g y ≠ 0 := by
    by_contra hn
    push Not at hn
    exact hg (SchwartzMap.ext hn)
  refine ContinuousLinearMap.coeFn_injective (l.continuous.ext_on PositivityTheory.ThKOwn.dense_compactSupport continuous_const
    fun φ hφ => ?_)
  obtain ⟨t, ht⟩ := hφ.isCompact.elim_finite_subcover (fun a : X => {x | g (x - a) ≠ 0})
    (fun a => isOpen_ne_fun (g.continuous.comp (continuous_id.sub continuous_const)) continuous_const)
    fun x _ => mem_iUnion.2 ⟨x - y, by simpa using hy⟩
  let W : X → ℂ := fun x => ∑ a ∈ t, starRingEnd ℂ (g (x - a)) * g (x - a)
  have hW : ∀ x ∈ tsupport φ, W x ≠ 0 := fun x hx => by
    obtain ⟨a, ha, hx'⟩ := mem_iUnion₂.1 (ht hx)
    have : W x = ((∑ a ∈ t, Complex.normSq (g (x - a)) : ℝ) : ℂ) := by
      simp only [W, Complex.ofReal_sum, Complex.normSq_eq_conj_mul_self]
    rw [this, Complex.ofReal_ne_zero]
    exact (Finset.sum_pos' (f := fun a => Complex.normSq (g (x - a))) (fun _ _ => Complex.normSq_nonneg _) ⟨a, ha, Complex.normSq_pos.2 hx'⟩).ne'
  have hs : ∀ a, ContDiff ℝ ∞ fun x => g (x - a) := fun a => (g.smooth ⊤).comp (contDiff_id.sub contDiff_const)
  have hc : ∀ a, ContDiff ℝ ∞ fun x => starRingEnd ℂ (g (x - a)) := fun a => Complex.conjCLE.contDiff.comp (hs a)
  have hWs : ContDiff ℝ ∞ W := ContDiff.sum fun a _ => (hc a).mul (hs a)
  have hsup : ∀ a, HasCompactSupport fun x => φ x * (starRingEnd ℂ (g (x - a)) * (W x)⁻¹) := fun a => hφ.mul_right
  have hsm : ∀ a, ContDiff ℝ ∞ fun x => φ x * (starRingEnd ℂ (g (x - a)) * (W x)⁻¹) := fun a =>
    contDiff_iff_contDiffAt.2 fun x => by
      by_cases hx : x ∈ tsupport φ
      · exact (φ.smooth ⊤).contDiffAt.mul ((hc a).contDiffAt.mul (hWs.contDiffAt.inv (hW x hx)))
      · refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
        filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hx] with y hy
        rw [hy]; simp
  have e : φ = ∑ a ∈ t, SchwartzMap.smulLeftCLM ℂ ((hsup a).toSchwartzMap (hsm a)) (SchwartzMap.compSubConstCLM ℂ a g) := by
    ext x
    rw [SchwartzMap.sum_apply]
    simp only [SchwartzMap.smulLeftCLM_apply_apply (SchwartzMap.hasTemperateGrowth _), SchwartzMap.compSubConstCLM_apply,
      smul_eq_mul, HasCompactSupport.toSchwartzMap_toFun]
    by_cases hx : x ∈ tsupport φ
    · have : ∀ a, φ x * (starRingEnd ℂ (g (x - a)) * (W x)⁻¹) * g (x - a) =
          φ x * (W x)⁻¹ * (starRingEnd ℂ (g (x - a)) * g (x - a)) := fun a => by ring
      simp only [this, ← Finset.mul_sum]
      rw [mul_assoc, inv_mul_cancel₀ (hW x hx), mul_one]
    · simp [image_eq_zero_of_notMem_tsupport hx]
  change l φ = 0
  rw [e, map_sum]
  exact Finset.sum_eq_zero fun a _ => kill_mul hS l _ (fun L => h L a) _
end PositivityTheory.ThKG.Loc.Bump
