-- Prove2me | Definitions.hex_aa.hex_ff.Def_GroundTheory_AutomorphicForms_FourierWhittaker_AlgebraMapIntegerMemIntegralFiniteAdeles
-- name    : GroundTheory_AutomorphicForms_FourierWhittaker_AlgebraMapIntegerMemIntegralFiniteAdeles
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-29T22:06:12.923958+00:00
-- url     : https://prove2.me/theorems/aaff1233-83a7-567b-8e7f-969ee2b9ef6f
-- title:
--   Algebra Map Integer Mem Integral Finite Adeles
-- statement:
--   Definitions and structural lemmas for Algebra Map Integer Mem Integral Finite Adeles, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/FourierWhittaker/AlgebraMapIntegerMemIntegralFiniteAdeles.lean

import Mathlib
import Definitions.hex_13.hex_f1.Def_GroundTheory_AutomorphicForms_FourierWhittaker_Series
import Definitions.hex_03.hex_9b.Def_GroundTheory_GlobalFields_TateThesis_LatticePoisson
import Definitions.hex_9f.hex_00.Def_GroundTheory_GlobalFields_TateThesis_AdeleScaling
import Theorems.hex_93.hex_70.Thm_GroundTheory_Automorphic_AdelicGLn_diagonal_apply
import Theorems.hex_25.hex_39.Thm_GroundTheory_Automorphic_AutomorphicForm_IsAutomorphicForm_continuous
import Theorems.hex_2f.hex_c7.Thm_GroundTheory_Automorphic_FourierWhittaker_algebraMap_mem_vecLattice
import Theorems.hex_aa.hex_be.Thm_GroundTheory_Automorphic_FourierWhittaker_matEquiv_apply
import Theorems.hex_95.hex_ea.Thm_GroundTheory_Automorphic_GLnLocal_quotientEquivLattice_mk
import Theorems.hex_80.hex_04.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_AdL_apply
import Theorems.hex_86.hex_49.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_Ad_one
import Theorems.hex_8e.hex_80.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_IsTestFunction_continuous
import Theorems.hex_61.hex_e2.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_coe_Ad
import Theorems.hex_df.hex_e1.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_coe_bracket
import Theorems.hex_0a.hex_b2.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_coe_rightDerivEnd
import Theorems.hex_52.hex_ca.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_coe_rightTranslateEnd
import Theorems.hex_b4.hex_f8.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_derivLie_apply
import Theorems.hex_3c.hex_59.Thm_GroundTheory_Automorphic_Reduction_chamberCoords_castSucc
import Theorems.hex_04.hex_0b.Thm_GroundTheory_Automorphic_Reduction_chamberCoords_last
import Theorems.hex_14.hex_cc.Thm_GroundTheory_Automorphic_Reduction_coe_blockOneHom
import Theorems.hex_2d.hex_d9.Thm_GroundTheory_Automorphic_Reduction_coe_diagUnits
import Theorems.hex_74.hex_aa.Thm_GroundTheory_Automorphic_Reduction_finAt_apply
import Theorems.hex_a0.hex_32.Thm_GroundTheory_Automorphic_Reduction_finEval_apply
import Theorems.hex_47.hex_cb.Thm_GroundTheory_Automorphic_Reduction_glNormOneSplitting_symm_apply
import Theorems.hex_44.hex_41.Thm_GroundTheory_Automorphic_Reduction_infAt_apply
import Theorems.hex_d1.hex_45.Thm_GroundTheory_Automorphic_Reduction_infEval_apply
import Theorems.hex_a5.hex_26.Thm_GroundTheory_Automorphic_RestrictedProduct_matrixUnitsEquiv_apply
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm
import Theorems.hex_f7.hex_5f.Thm_GroundTheory_Automorphic_UnitaryRep_coe_restrict_apply
import Theorems.hex_ad.hex_41.Thm_GroundTheory_Automorphic_coe_diagConj
import Theorems.hex_4d.hex_d9.Thm_GroundTheory_Automorphic_coe_iwasawaHomeomorph_apply
import Theorems.hex_e5.hex_41.Thm_GroundTheory_Automorphic_diagUnipotentHomeomorph_apply
import Theorems.hex_a4.hex_54.Thm_GroundTheory_Automorphic_iwasawaDelta_one
import Theorems.hex_b7.hex_a6.Thm_GroundTheory_Global_IdeleClassGroup_ideleModule_mk
import Theorems.hex_00.hex_9b.Thm_GroundTheory_Global_IdeleGroup_coe_finiteEmbedding
import Theorems.hex_16.hex_4a.Thm_GroundTheory_Global_IdeleGroup_coe_finiteProj
import Theorems.hex_04.hex_92.Thm_GroundTheory_Global_IdeleGroup_coe_finiteProj_diagonal
import Theorems.hex_4e.hex_63.Thm_GroundTheory_Global_IdeleGroup_coe_infiniteEmbedding
import Theorems.hex_f3.hex_08.Thm_GroundTheory_Global_IdeleGroup_coe_infiniteProj
import Theorems.hex_cb.hex_99.Thm_GroundTheory_Global_IdeleGroup_coe_infiniteProj_diagonal
import Theorems.hex_c7.hex_30.Thm_GroundTheory_Global_IdeleGroup_coe_standardOpenSubgroupEquiv_symm_apply
import Theorems.hex_f7.hex_08.Thm_GroundTheory_Global_IdeleGroup_coe_unitsToUnits
import Theorems.hex_a4.hex_30.Thm_GroundTheory_Global_IdeleGroup_finiteAdeleSingle_apply_self
import Theorems.hex_01.hex_52.Thm_GroundTheory_Global_IdeleGroup_finiteProj_finiteEmbedding
import Theorems.hex_32.hex_dd.Thm_GroundTheory_Global_IdeleGroup_finiteProj_infiniteEmbedding
import Theorems.hex_75.hex_53.Thm_GroundTheory_Global_IdeleGroup_finiteUnitsEquiv_apply
import Theorems.hex_7d.hex_23.Thm_GroundTheory_Global_IdeleGroup_infiniteProj_finiteEmbedding
import Theorems.hex_c6.hex_e8.Thm_GroundTheory_Global_IdeleGroup_infiniteProj_infiniteEmbedding
import Theorems.hex_df.hex_db.Thm_GroundTheory_Global_IdeleGroup_prodRestrictedEquiv_apply_fst
import Theorems.hex_13.hex_87.Thm_GroundTheory_Global_IdeleGroup_prodRestrictedEquiv_apply_snd
import Theorems.hex_f4.hex_50.Thm_GroundTheory_Global_IdeleGroup_standardOpenSubgroupEquiv_apply_fst
import Theorems.hex_00.hex_61.Thm_GroundTheory_Global_IdeleGroup_standardOpenSubgroupEquiv_apply_snd
import Theorems.hex_58.hex_1c.Thm_GroundTheory_Global_RestrictedProduct_continuousUnitsEquiv_apply
import Theorems.hex_f8.hex_84.Thm_GroundTheory_Global_adeleRing_mul_fst
import Theorems.hex_18.hex_00.Thm_GroundTheory_Global_adeleRing_mul_snd
import Theorems.hex_0c.hex_34.Thm_GroundTheory_Global_coe_finiteSingleUnits
import Theorems.hex_17.hex_07.Thm_GroundTheory_Global_coe_integerEquivAdicCompletionIntegers
import Theorems.hex_a1.hex_c6.Thm_GroundTheory_Global_continuous_infiniteAdeleInl
import Theorems.hex_61.hex_69.Thm_GroundTheory_Global_continuous_mixedToInfinite
import Theorems.hex_0d.hex_5b.Thm_GroundTheory_Global_finiteAdeleEval_apply
import Theorems.hex_e2.hex_48.Thm_GroundTheory_Global_finiteAdeleInr_fst
import Theorems.hex_ad.hex_96.Thm_GroundTheory_Global_finiteAdeleInr_snd
import Theorems.hex_05.hex_c8.Thm_GroundTheory_Global_finiteAdeleSingleAdd_apply_self
import Theorems.hex_2e.hex_2a.Thm_GroundTheory_Global_homeomorphMixedSpace_algebraMap
import Theorems.hex_85.hex_44.Thm_GroundTheory_Global_homeomorphMixedSpace_mixedToInfinite
import Theorems.hex_f4.hex_5f.Thm_GroundTheory_Global_infiniteAdeleInl_fst
import Theorems.hex_d3.hex_d5.Thm_GroundTheory_Global_infiniteAdeleInl_snd
import Theorems.hex_73.hex_db.Thm_GroundTheory_Global_infinitePlaceIncl_snd
import Theorems.hex_96.hex_c2.Thm_GroundTheory_Global_mixedToInfinite_homeomorphMixedSpace
import Theorems.hex_9e.hex_3d.Thm_GroundTheory_Global_mixedToInfinite_mixedEmbedding
import Theorems.hex_62.hex_08.Thm_GroundTheory_Global_residueFieldEquiv_mk
import Theorems.hex_10.hex_f2.Thm_P2M_GroundTheory_Automorphic_AutomorphicForm_gkModule___apply_07c502f74a67
import Theorems.hex_2f.hex_f6.Thm_P2M_GroundTheory_Automorphic_AutomorphicForm_gkModule___apply_8b9feb6314fb
import Theorems.hex_22.hex_07.Thm_P2M_GroundTheory_Automorphic_IsExpLieAlgebra_gkModule___apply_5d0ada4687d5
import Theorems.hex_44.hex_1d.Thm_P2M_GroundTheory_Automorphic_IsExpLieAlgebra_gkModule___apply_af7e43e2c7fe
import Theorems.hex_4f.hex_fd.Thm_P2M_GroundTheory_Automorphic_IsExpLieAlgebra_rightUAction___d9062316eb7b
import Theorems.hex_59.hex_ff.Thm_P2M_GroundTheory_Automorphic_IsExpLieAlgebra_uAction___195cbae0e32a
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Automorphic.AdelicGLn.diagonal_apply
attribute [local simp] GroundTheory.Automorphic.FourierWhittaker.matEquiv_apply
attribute [local simp] GroundTheory.Automorphic.GLnLocal.quotientEquivLattice_mk
attribute [local simp] GroundTheory.Automorphic.IsExpLieAlgebra.AdL_apply
attribute [local simp] GroundTheory.Automorphic.IsExpLieAlgebra.Ad_one
attribute [local simp] GroundTheory.Automorphic.IsExpLieAlgebra.coe_Ad
attribute [local simp] GroundTheory.Automorphic.IsExpLieAlgebra.coe_bracket
attribute [local simp] GroundTheory.Automorphic.IsExpLieAlgebra.coe_rightDerivEnd
attribute [local simp] GroundTheory.Automorphic.IsExpLieAlgebra.coe_rightTranslateEnd
attribute [local simp] GroundTheory.Automorphic.IsExpLieAlgebra.derivLie_apply
attribute [local simp] GroundTheory.Automorphic.Reduction.chamberCoords_castSucc
attribute [local simp] GroundTheory.Automorphic.Reduction.chamberCoords_last
attribute [local simp] GroundTheory.Automorphic.Reduction.coe_blockOneHom
attribute [local simp] GroundTheory.Automorphic.Reduction.coe_diagUnits
attribute [local simp] GroundTheory.Automorphic.Reduction.finAt_apply
attribute [local simp] GroundTheory.Automorphic.Reduction.finEval_apply
attribute [local simp] GroundTheory.Automorphic.Reduction.glNormOneSplitting_symm_apply
attribute [local simp] GroundTheory.Automorphic.Reduction.infAt_apply
attribute [local simp] GroundTheory.Automorphic.Reduction.infEval_apply
attribute [local simp] GroundTheory.Automorphic.RestrictedProduct.matrixUnitsEquiv_apply
attribute [local simp] GroundTheory.Automorphic.UnitaryRep.coe_restrict_apply
attribute [local simp] GroundTheory.Automorphic.coe_diagConj
attribute [local simp] GroundTheory.Automorphic.coe_iwasawaHomeomorph_apply
attribute [local simp] GroundTheory.Automorphic.diagUnipotentHomeomorph_apply
attribute [local simp] GroundTheory.Automorphic.iwasawaDelta_one
attribute [local simp] GroundTheory.Global.IdeleClassGroup.ideleModule_mk
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_finiteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_finiteProj
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_finiteProj_diagonal
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_infiniteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_infiniteProj
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_infiniteProj_diagonal
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_standardOpenSubgroupEquiv_symm_apply
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_unitsToUnits
attribute [local simp] GroundTheory.Global.IdeleGroup.finiteAdeleSingle_apply_self
attribute [local simp] GroundTheory.Global.IdeleGroup.finiteProj_finiteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.finiteProj_infiniteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.finiteUnitsEquiv_apply
attribute [local simp] GroundTheory.Global.IdeleGroup.infiniteProj_finiteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.infiniteProj_infiniteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.prodRestrictedEquiv_apply_fst
attribute [local simp] GroundTheory.Global.IdeleGroup.prodRestrictedEquiv_apply_snd
attribute [local simp] GroundTheory.Global.IdeleGroup.standardOpenSubgroupEquiv_apply_fst
attribute [local simp] GroundTheory.Global.IdeleGroup.standardOpenSubgroupEquiv_apply_snd
attribute [local simp] GroundTheory.Global.RestrictedProduct.continuousUnitsEquiv_apply
attribute [local simp] GroundTheory.Global.adeleRing_mul_fst
attribute [local simp] GroundTheory.Global.adeleRing_mul_snd
attribute [local simp] GroundTheory.Global.coe_finiteSingleUnits
attribute [local simp] GroundTheory.Global.coe_integerEquivAdicCompletionIntegers
attribute [local simp] GroundTheory.Global.finiteAdeleEval_apply
attribute [local simp] GroundTheory.Global.finiteAdeleInr_fst
attribute [local simp] GroundTheory.Global.finiteAdeleInr_snd
attribute [local simp] GroundTheory.Global.finiteAdeleSingleAdd_apply_self
attribute [local simp] GroundTheory.Global.infiniteAdeleInl_fst
attribute [local simp] GroundTheory.Global.infiniteAdeleInl_snd
attribute [local simp] GroundTheory.Global.infinitePlaceIncl_snd
attribute [local simp] GroundTheory.Global.residueFieldEquiv_mk
attribute [local simp] P2M_GroundTheory_Automorphic_AutomorphicForm_gkModule___apply_07c502f74a67
attribute [local simp] P2M_GroundTheory_Automorphic_AutomorphicForm_gkModule___apply_8b9feb6314fb
attribute [local simp] P2M_GroundTheory_Automorphic_IsExpLieAlgebra_gkModule___apply_5d0ada4687d5
attribute [local simp] P2M_GroundTheory_Automorphic_IsExpLieAlgebra_gkModule___apply_af7e43e2c7fe
attribute [local simp] P2M_GroundTheory_Automorphic_IsExpLieAlgebra_rightUAction___d9062316eb7b
attribute [local simp] P2M_GroundTheory_Automorphic_IsExpLieAlgebra_uAction___195cbae0e32a


set_option autoImplicit false
open NumberField NumberField.mixedEmbedding MeasureTheory Topology Set Filter IsDedekindDomain
  Module
open scoped NumberField.AdeleRing FourierTransform
namespace GroundTheory.Automorphic
noncomputable section
namespace FourierWhittaker
set_option linter.unusedSectionVars false
variable {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι]
variable (K) in

abbrev BIdx : Type _ := Free.ChooseBasisIndex ℤ (𝓞 K)
def ofCoord (t : BIdx K → ℝ) : InfiniteAdeleRing K :=
  GroundTheory.Global.mixedToInfinite K ((latticeBasis K).equivFun.symm t)
def coordOf (y : InfiniteAdeleRing K) : BIdx K → ℝ :=
  (latticeBasis K).equivFun (GroundTheory.Global.homeomorphMixedSpace K y)
theorem ofCoord_coordOf (y : InfiniteAdeleRing K) : ofCoord (coordOf y) = y := by
  rw [ofCoord, coordOf, LinearEquiv.symm_apply_apply,
    GroundTheory.Global.mixedToInfinite_homeomorphMixedSpace]
theorem coordOf_ofCoord (t : BIdx K → ℝ) : coordOf (ofCoord t) = t := by
  rw [coordOf, ofCoord, GroundTheory.Global.homeomorphMixedSpace_mixedToInfinite,
    LinearEquiv.apply_symm_apply]
theorem ofCoord_add (s t : BIdx K → ℝ) : ofCoord (s + t) = ofCoord s + ofCoord t := by
  simp [ofCoord, map_add]
theorem continuous_ofCoord : Continuous (ofCoord (K := K)) :=
  GroundTheory.Global.continuous_mixedToInfinite.comp (LinearMap.continuous_of_finiteDimensional _)
theorem homeomorphMixedSpace_ofCoord (t : BIdx K → ℝ) :
    GroundTheory.Global.homeomorphMixedSpace K (ofCoord t) = ∑ j, t j • latticeBasis K j := by
  rw [ofCoord, GroundTheory.Global.homeomorphMixedSpace_mixedToInfinite, Basis.equivFun_symm_apply]
theorem homeomorphMixedSpace_algebraMap (q : K) :
    GroundTheory.Global.homeomorphMixedSpace K (algebraMap K (InfiniteAdeleRing K) q) = mixedEmbedding K q := by
  rw [← GroundTheory.Global.mixedToInfinite_mixedEmbedding, GroundTheory.Global.homeomorphMixedSpace_mixedToInfinite]
theorem ofCoord_intCast (n : BIdx K → ℤ) :
    ofCoord (fun j => (n j : ℝ)) =
      algebraMap K (InfiniteAdeleRing K) (algebraMap (𝓞 K) K (∑ j, n j • RingOfIntegers.basis K j)) := by
  apply (GroundTheory.Global.homeomorphMixedSpace K).injective
  rw [homeomorphMixedSpace_ofCoord, homeomorphMixedSpace_algebraMap, map_sum, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [latticeBasis_apply, integralBasis_apply, map_zsmul, map_zsmul, Int.cast_smul_eq_zsmul]
variable (K) in

def traceDualBasis : Basis (BIdx K) ℚ K :=
  (Algebra.traceForm ℚ K).dualBasis (traceForm_nondegenerate ℚ K) (integralBasis K)
def dualVec (n : ι × BIdx K → ℤ) : ι → K := fun i => ∑ j, (n (i, j) : ℚ) • traceDualBasis K j
def torusPt (t : ι × BIdx K → ℝ) : ι → 𝔸[K] :=
  fun i => GroundTheory.Global.infiniteAdeleInl (ofCoord fun j => t (i, j))
theorem continuous_torusPt : Continuous (torusPt (K := K) (ι := ι)) :=
  continuous_pi fun i => GroundTheory.Global.continuous_infiniteAdeleInl.comp
    (continuous_ofCoord.comp (continuous_pi fun j => continuous_apply (i, j)))
theorem infiniteAdeleInl_algebraMap (y : InfiniteAdeleRing K) (a : K) :
    GroundTheory.Global.infiniteAdeleInl (y + algebraMap K (InfiniteAdeleRing K) a) =
      algebraMap K 𝔸[K] a + (GroundTheory.Global.infiniteAdeleInl y +
        GroundTheory.Global.finiteAdeleInr (-algebraMap K (FiniteAdeleRing (𝓞 K) K) a)) := by
  refine Prod.ext (α := InfiniteAdeleRing K) (β := FiniteAdeleRing (𝓞 K) K) ?_ ?_
  · show y + algebraMap K (InfiniteAdeleRing K) a = algebraMap K (InfiniteAdeleRing K) a + (y + 0)
    rw [add_zero, add_comm]
  · show (0 : FiniteAdeleRing (𝓞 K) K) = algebraMap K (FiniteAdeleRing (𝓞 K) K) a +
      (0 + -algebraMap K (FiniteAdeleRing (𝓞 K) K) a)
    rw [zero_add, add_neg_cancel]
theorem algebraMap_integer_mem_integralFiniteAdeles (a : 𝓞 K) :
    algebraMap K (FiniteAdeleRing (𝓞 K) K) (algebraMap (𝓞 K) K a) ∈
      GroundTheory.Global.integralFiniteAdeles (𝓞 K) K :=
  fun v => GroundTheory.Global.coe_algebraMap_mem_adicCompletionIntegers v a
structure IsIntegralPeriodic (f : (ι → 𝔸[K]) → ℂ) : Prop where
  continuous : Continuous f
  periodic : ∀ ξ ∈ vecLattice K ι, ∀ x, f (ξ + x) = f x
  finite : ∀ x (z : ι → FiniteAdeleRing (𝓞 K) K),
    (∀ i, z i ∈ GroundTheory.Global.integralFiniteAdeles (𝓞 K) K) →
      f (x + fun i => GroundTheory.Global.finiteAdeleInr (z i)) = f x
theorem IsIntegralPeriodic.apply_torusPt_add_intCast {f : (ι → 𝔸[K]) → ℂ}
    (hf : IsIntegralPeriodic f) (t : ι × BIdx K → ℝ) (n : ι × BIdx K → ℤ) :
    f (torusPt (t + fun p => (n p : ℝ))) = f (torusPt t) := by
  set a : ι → 𝓞 K := fun i => ∑ j, n (i, j) • RingOfIntegers.basis K j
  have e : torusPt (t + fun p => (n p : ℝ)) =
      (fun i => algebraMap K 𝔸[K] (algebraMap (𝓞 K) K (a i))) +
      (torusPt t + fun i => GroundTheory.Global.finiteAdeleInr
        (-algebraMap K (FiniteAdeleRing (𝓞 K) K) (algebraMap (𝓞 K) K (a i)))) := by
    funext i
    simp only [torusPt, Pi.add_apply]
    rw [show (fun j => t (i, j) + (n (i, j) : ℝ)) = (fun j => t (i, j)) + fun j => (n (i, j) : ℝ)
      from rfl, ofCoord_add, ofCoord_intCast, infiniteAdeleInl_algebraMap]
  rw [e, hf.periodic _ (algebraMap_mem_vecLattice _), hf.finite _ _ fun i =>
    neg_mem (algebraMap_integer_mem_integralFiniteAdeles (a i))]
theorem IsIntegralPeriodic.factorsThrough {f : (ι → 𝔸[K]) → ℂ} (hf : IsIntegralPeriodic f) :
    Function.FactorsThrough (fun t => f (torusPt t))
      (GroundTheory.Global.LatticePoisson.toTorus (ι := ι × BIdx K)) := by
  intro x y hxy
  have hk : ∀ p, ∃ k : ℤ, y p = x p + k := by
    intro p
    have hp : ((x p : ℝ) : UnitAddCircle) = (y p : UnitAddCircle) := congrFun hxy p
    obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp (QuotientAddGroup.eq.mp hp)
    refine ⟨k, ?_⟩
    simp only [zsmul_eq_mul, mul_one] at hk
    linarith
  choose k hk using hk
  have hy : y = x + fun p => (k p : ℝ) := funext fun p => by simp [hk]
  show f (torusPt x) = f (torusPt y)
  rw [hy, hf.apply_torusPt_add_intCast]
def IsIntegralPeriodic.torusFun {f : (ι → 𝔸[K]) → ℂ} (hf : IsIntegralPeriodic f) :
    C(UnitAddTorus (ι × BIdx K), ℂ) :=
  GroundTheory.Global.LatticePoisson.isQuotientMap_toTorus.lift
    ⟨fun t => f (torusPt t), hf.continuous.comp continuous_torusPt⟩ hf.factorsThrough
variable (K ι) in

def infDomain : Set (ι → InfiniteAdeleRing K) :=
  Set.univ.pi fun _ => GroundTheory.Global.fundamentalSetInfinite K
variable (K ι) in

def finDomain : Set (ι → FiniteAdeleRing (𝓞 K) K) :=
  Set.univ.pi fun _ => (GroundTheory.Global.integralFiniteAdeles (𝓞 K) K : Set (FiniteAdeleRing (𝓞 K) K))
def coordEquiv : (ι × BIdx K → ℝ) ≃+ (ι → InfiniteAdeleRing K) where
  toFun t i := ofCoord fun j => t (i, j)
  invFun y p := coordOf (y p.1) p.2
  left_inv t := by
    funext p
    show coordOf (ofCoord fun j => t (p.1, j)) p.2 = t p
    rw [coordOf_ofCoord]
  right_inv y := by
    funext i
    show ofCoord (fun j => coordOf (y i) j) = y i
    exact ofCoord_coordOf (y i)
  map_add' s t := by
    funext i
    exact ofCoord_add (fun j => s (i, j)) (fun j => t (i, j))
variable (K ι) in

def cube : Set (ι × BIdx K → ℝ) := {t | ∀ p, t p ∈ Ico (0 : ℝ) 1}
end FourierWhittaker
end
end GroundTheory.Automorphic


