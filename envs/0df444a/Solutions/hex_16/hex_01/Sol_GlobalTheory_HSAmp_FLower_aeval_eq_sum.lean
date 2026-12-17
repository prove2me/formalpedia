-- Prove2me | solution 1 for GlobalTheory.HSAmp.FLower.aeval_eq_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T15:54:35.929492+00:00
-- url     : https://prove2.me/submissions/7d81844a-e2d9-4ec9-8680-f56dc8b21bf3

import Mathlib
import Definitions.hex_46.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsRatioOfWeight
import Definitions.hex_a4.hex_56.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__GeometricallyConnectedOfIsIsoRestrict_f3ea578707b0384e
import Definitions.hex_d1.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermLineBundlePairSectionsMulMemNormMul
import Definitions.hex_a5.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermPairPowSectionMemAndNormPow
import Definitions.hex_f5.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAdditiveSectionValueUnitFrameStatement
import Definitions.hex_c8.hex_34.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousHermSectionValueMulConjAndNormBoundedStatement
import Definitions.hex_0b.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SectionQuotientsTranscendenceBasisBasepointFreeStatement
import Definitions.hex_e8.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFunctionFieldBasisOfSectionsStatement
import Definitions.hex_ea.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CardBoundedHomogeneousIntFormFamiliesStatement
import Definitions.hex_97.hex_82.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HomogeneousFormCombinationEqZeroIndependentStatement
import Definitions.hex_91.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProjArithFunctionFieldCharZeroTrdegStatement
import Definitions.hex_32.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArithHilbertSamuelLowerBoundCountRankAmple
import Theorems.hex_58.hex_6b.Thm_Formalism_L2_Pj_FrCov_Rl_map
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_b4.hex_ab.Thm_GlobalTheory_QCoh_mem_support_iff
import Theorems.hex_bf.hex_31.Thm_GlobalTheory_QCoh_notMem_support_iff
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_7a.hex_f9.Thm_GlobalTheory_SqZero_IsAway_mem_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_2c.hex_d0.Thm_GlobalTheory_TorusQuotientLift_Graded_mem_map
import Theorems.hex_21.hex_62.Thm_GlobalTheory_VMetric_IsCInf_map
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_db.hex_37.Thm_GlobalTheory_ZH_WeightBound_support
import Theorems.hex_b3.hex_6a.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hsub
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace Filter Topology MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.ArInt GlobalTheory.CxPts GlobalTheory.Cartier GlobalTheory.VolBr GlobalTheory.HSAmp
open GlobalTheory GlobalTheory.HSAmp GlobalTheory.HSAmp.FLower
open MvPolynomial
namespace GlobalTheory.HSAmp.FLower
theorem _root_.solution {K : Type} [CommRing K] {D q : ℕ} (x : Fin (D + 1) → K) (T : MvPolynomial (Fin (D + 1)) ℤ)
    (hT : T.IsHomogeneous q) : aeval x T = ∑ α : Deg D q, coeff α.1 T • xm x α.1 := by
  rw [aeval_def, eval₂_eq']
  have hsub : T.support ⊆ Finset.univ.map (Function.Embedding.subtype fun α : Fin (D + 1) →₀ ℕ => α.degree = q) := by
    intro d hd
    have h := hT (mem_support_iff.1 hd)
    refine Finset.mem_map.2 ⟨⟨d, ?_⟩, Finset.mem_univ _, rfl⟩
    rw [Finsupp.degree_eq_weight_one]; exact h
  rw [Finset.sum_subset hsub (fun d _ hd => by rw [notMem_support_iff.1 hd, map_zero, zero_mul]), Finset.sum_map]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [zsmul_eq_mul, xm, algebraMap_int_eq, eq_intCast]
  rfl
end GlobalTheory.HSAmp.FLower
