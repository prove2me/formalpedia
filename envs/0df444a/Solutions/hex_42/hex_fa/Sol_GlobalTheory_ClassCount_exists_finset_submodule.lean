-- Prove2me | solution 1 for GlobalTheory.ClassCount.exists_finset_submodule
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T23:17:02.603371+00:00
-- url     : https://prove2.me/submissions/4023e6e7-042e-4120-97f2-d4b2c5618ef2

import Mathlib
import Definitions.hex_b2.hex_22.Def_ReciprocityTheory_SemistableReduction_SemiAll
import Definitions.hex_98.hex_1b.Def_ReciprocityTheory_SemistableReduction_SemiDegZ
import Definitions.hex_91.hex_45.Def_ReciprocityTheory_SemistableReduction_LatTest
import Definitions.hex_83.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_CmApproximationTransference
import Definitions.hex_df.hex_89.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsThickPointHyperbolic
import Definitions.hex_af.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsFinsetTypesOfBoundedBases
import Definitions.hex_52.hex_35.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsFinsetSelfDualClassesHerm
import Theorems.hex_61.hex_14.Thm_GlobalTheory_BoundedBasis_exists_generators_mod_smul
import Theorems.hex_e4.hex_dd.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_add
import Theorems.hex_42.hex_b8.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_cc
import Theorems.hex_fd.hex_07.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_eq_zero
import Theorems.hex_6f.hex_10.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_intCast
import Theorems.hex_cb.hex_3e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_inv
import Theorems.hex_6c.hex_e1.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_mul
import Theorems.hex_88.hex_d7.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_natCast
import Theorems.hex_b2.hex_3f.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_neg
import Theorems.hex_dd.hex_5b.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_one
import Theorems.hex_c7.hex_78.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_sub
import Theorems.hex_1d.hex_5e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_zero
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_c0.hex_69.Thm_ReciprocityTheory_MultiplicativeHeights_SemiDegIdx_consZero_succ
import Theorems.hex_18.hex_09.Thm_ReciprocityTheory_MultiplicativeHeights_SemiDegIdx_consZero_zero
import Theorems.hex_48.hex_dd.Thm_ReciprocityTheory_MultiplicativeHeights_waExt_last
import Theorems.hex_38.hex_bd.Thm_ReciprocityTheory_MultiplicativeHeights_waExt_mid
import Theorems.hex_d6.hex_2e.Thm_ReciprocityTheory_MultiplicativeHeights_waExt_zero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_add
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_cc
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_eq_zero
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_intCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_inv
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_mul
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_natCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_neg
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_one
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_sub
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_zero
attribute [local simp] ReciprocityTheory.MultiplicativeHeights.SemiDegIdx.consZero_succ
attribute [local simp] ReciprocityTheory.MultiplicativeHeights.SemiDegIdx.consZero_zero
attribute [local simp] ReciprocityTheory.MultiplicativeHeights.waExt_last
attribute [local simp] ReciprocityTheory.MultiplicativeHeights.waExt_mid
attribute [local simp] ReciprocityTheory.MultiplicativeHeights.waExt_zero



set_option autoImplicit false
open NumberField Matrix Module Submodule ReciprocityTheory.MultiplicativeHeights ComplexConjugate
open ReciprocityTheory.ChartRestriction.G.FD (herm cc fdeg dE)
open scoped ComplexOrder MatrixOrder
open GlobalTheory
open GlobalTheory.ClassCount
namespace GlobalTheory.ClassCount
theorem _root_.solution {R : Type} [CommRing R] [IsDedekindDomain R] {r : ℕ}
    (N : Matrix (Fin r) (Fin r) R) (hN : N.det ≠ 0)
    [Finite ((Fin r → R) ⧸ LinearMap.range N.vecMulLinear)] :
    ∃ T : Finset (Submodule R (Fin r → R)),
      T.card ≤ Nat.card ((Fin r → R) ⧸ LinearMap.range N.vecMulLinear) ^ r ∧
      ∀ P, LinearMap.range N.vecMulLinear ≤ P → P ∈ T := by
  classical
  have := Fintype.ofFinite ((Fin r → R) ⧸ LinearMap.range N.vecMulLinear)
  refine ⟨Finset.univ.image fun y : Fin r → (Fin r → R) ⧸ LinearMap.range N.vecMulLinear =>
    (span R (Set.range y)).comap (LinearMap.range N.vecMulLinear).mkQ, ?_, fun P hP => ?_⟩
  · refine Finset.card_image_le.trans (le_of_eq ?_)
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Nat.card_eq_fintype_card]
  · obtain ⟨x, hx⟩ := BoundedBasis.exists_generators_mod_smul hN r P P.subtype
      P.injective_subtype
    refine Finset.mem_image.2 ⟨fun j => (LinearMap.range N.vecMulLinear).mkQ (x j),
      Finset.mem_univ _, le_antisymm ?_ fun m hm => ?_⟩
    · refine (comap_mono (q' := P.map (LinearMap.range N.vecMulLinear).mkQ) ?_).trans ?_
      · rw [span_le]
        rintro _ ⟨j, rfl⟩
        exact mem_map_of_mem (x j).2
      · rw [comap_map_mkQ]
        exact sup_le hP le_rfl
    · obtain ⟨c, m', h⟩ := hx ⟨m, hm⟩
      have h' := congrArg Subtype.val h
      simp only [Submodule.coe_add, Submodule.coe_sum, Submodule.coe_smul] at h'
      have h0 : (LinearMap.range N.vecMulLinear).mkQ (N.det • (m' : Fin r → R)) = 0 := by
        rw [mkQ_apply, Quotient.mk_eq_zero]
        exact ⟨m' ᵥ* N.adjugate, by
          rw [vecMulLinear_apply, vecMul_vecMul, adjugate_mul, vecMul_smul, vecMul_one]⟩
      rw [mem_comap, h', map_add, h0, add_zero, map_sum]
      refine sum_mem fun j _ => ?_
      rw [map_smul]
      exact smul_mem _ _ (subset_span ⟨j, rfl⟩)
end GlobalTheory.ClassCount
