-- Prove2me | solution 1 for GroundTheory.Global.exists_mixedSpace_char_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T07:48:15.161873+00:00
-- url     : https://prove2.me/submissions/24155794-3a25-4cce-8e7b-61d12666b3e7

import Mathlib
import Definitions.hex_bb.hex_42.Def_GroundTheory_GlobalFields_TateThesis_AdelicCharLocal
import Definitions.hex_6b.hex_41.Def_GroundTheory_GlobalFields_TateThesis_TracePairing
import Definitions.hex_6a.hex_3c.Def_GroundTheory_GlobalFields_TateThesis_ArchChars
import Definitions.hex_68.hex_e8.Def_GroundTheory_GlobalFields_TateThesis_NoSmallSubgroups
import Definitions.hex_82.hex_b3.Def_GroundTheory_GlobalFields_Adele_IdeleBasis
import Definitions.hex_07.hex_c1.Def_GroundTheory_GlobalFields_Adele_Compact
import Definitions.hex_1a.hex_7c.Def_GroundTheory_GlobalFields_TateThesis_AdelicCharDual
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
import Theorems.hex_46.hex_10.Thm_GroundTheory_Global_addChar_map_finsetSum
import Theorems.hex_a3.hex_d5.Thm_GroundTheory_Global_existsUnique_circleExp_of_continuous
import Theorems.hex_e2.hex_48.Thm_GroundTheory_Global_finiteAdeleInr_fst
import Theorems.hex_ad.hex_96.Thm_GroundTheory_Global_finiteAdeleInr_snd
import Theorems.hex_05.hex_c8.Thm_GroundTheory_Global_finiteAdeleSingleAdd_apply_self
import Theorems.hex_f4.hex_5f.Thm_GroundTheory_Global_infiniteAdeleInl_fst
import Theorems.hex_d3.hex_d5.Thm_GroundTheory_Global_infiniteAdeleInl_snd
import Theorems.hex_73.hex_db.Thm_GroundTheory_Global_infinitePlaceIncl_snd
import Theorems.hex_7f.hex_96.Thm_GroundTheory_Global_mixedTrace_mixedEmbedding
import Theorems.hex_62.hex_08.Thm_GroundTheory_Global_residueFieldEquiv_mk
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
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
attribute [local simp] GroundTheory.Global.finiteAdeleInr_fst
attribute [local simp] GroundTheory.Global.finiteAdeleInr_snd
attribute [local simp] GroundTheory.Global.finiteAdeleSingleAdd_apply_self
attribute [local simp] GroundTheory.Global.infiniteAdeleInl_fst
attribute [local simp] GroundTheory.Global.infiniteAdeleInl_snd
attribute [local simp] GroundTheory.Global.infinitePlaceIncl_snd
attribute [local simp] GroundTheory.Global.residueFieldEquiv_mk



set_option autoImplicit false
open GroundTheory GroundTheory.Global
open NumberField NumberField.InfinitePlace NumberField.InfinitePlace.Completion IsDedekindDomain
  IsDedekindDomain.HeightOneSpectrum NumberField.mixedEmbedding Topology Filter WithZero
open scoped NumberField.AdeleRing _root_.RestrictedProduct FourierTransform
noncomputable section
variable {K : Type*} [Field K] [NumberField K]
namespace GroundTheory.Global
theorem _root_.solution (χ : AddChar (mixedSpace K) Circle) (hχ : Continuous χ)
    (h1 : ∀ a : 𝓞 K, χ (mixedEmbedding K (algebraMap (𝓞 K) K a)) = 1) :
    ∃ ξ : K, (∀ a : 𝓞 K,
        Algebra.trace ℚ K (ξ * algebraMap (𝓞 K) K a) ∈ (algebraMap ℤ ℚ).range) ∧
      ∀ m : mixedSpace K, χ m = 𝐞 (-mixedTrace K (mixedEmbedding K ξ * m)) := by
  classical
  set b := latticeBasis K
  set ω := integralBasis K
  have hbω : ∀ i, b i = mixedEmbedding K (ω i) := fun i => latticeBasis_apply K i
  have hω : ∀ i, ω i = algebraMap (𝓞 K) K (RingOfIntegers.basis K i) := fun i =>
    integralBasis_apply K i

  have hline : ∀ i, ∃ τ : ℝ, ∀ t : ℝ, χ (t • b i) = Circle.exp (τ * t) := fun i =>
    (existsUnique_circleExp_of_continuous (fun t : ℝ => χ (t • b i))
      (hχ.comp (continuous_id.smul continuous_const))
      (fun s t => by rw [add_smul, AddChar.map_add_eq_mul])).exists
  choose τ hτ using hline
  have hn : ∀ i, ∃ n : ℤ, τ i = n * (2 * Real.pi) := fun i => by
    have h := hτ i 1
    rw [one_smul, mul_one, hbω, hω, h1] at h
    exact Circle.exp_eq_one.mp h.symm
  choose n hn using hn

  set ωd := (Algebra.traceForm ℚ K).dualBasis (traceForm_nondegenerate ℚ K) ω
  set ξ : K := -∑ j, (n j : ℚ) • ωd j
  have hξω : ∀ i, Algebra.trace ℚ K (ξ * ω i) = -(n i : ℚ) := by
    intro i
    have : ∀ j, Algebra.trace ℚ K (ωd j * ω i) = if i = j then 1 else 0 := fun j => by
      rw [← Algebra.traceForm_apply]
      exact LinearMap.BilinForm.apply_dualBasis_left _ _ _ _
    simp only [ξ, neg_mul, map_neg, Finset.sum_mul, map_sum, smul_mul_assoc, map_smul, this,
      smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  refine ⟨ξ, fun a => ?_, fun m => ?_⟩
  · have ha : algebraMap (𝓞 K) K a = ∑ i, ((RingOfIntegers.basis K).repr a i : ℤ) • ω i := by
      conv_lhs => rw [← (RingOfIntegers.basis K).sum_repr a]
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_zsmul, hω]
    refine ⟨-∑ i, ((RingOfIntegers.basis K).repr a i : ℤ) * n i, ?_⟩
    rw [eq_intCast, ha, Finset.mul_sum, map_sum]
    push_cast
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [zsmul_eq_mul, mul_left_comm, show ((((RingOfIntegers.basis K).repr a i : ℤ)) : K) =
      algebraMap ℚ K ((RingOfIntegers.basis K).repr a i : ℚ) by simp, ← Algebra.smul_def,
      map_smul, hξω, smul_eq_mul]
    ring
  · conv_lhs => rw [← b.sum_repr m]
    rw [addChar_map_finsetSum]
    have hT : mixedTrace K (mixedEmbedding K ξ * ∑ i, b.repr m i • b i) =
        -∑ i, b.repr m i * n i := by
      rw [Finset.mul_sum, map_sum]
      simp only [mul_smul_comm, map_smul, hbω, ← map_mul, mixedTrace_mixedEmbedding, hξω,
        smul_eq_mul, Rat.cast_neg, Rat.cast_intCast, mul_neg, Finset.sum_neg_distrib]
    conv_rhs => rw [← b.sum_repr m, hT, neg_neg, addChar_map_finsetSum]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [hτ, hn, Real.fourierChar_apply']
    congr 1
    ring
end GroundTheory.Global
