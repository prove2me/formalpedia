-- Prove2me | solution 1 for GlobalTheory.TrueGeo.ArUniq.Reads.pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-07T19:09:23.481255+00:00
-- url     : https://prove2.me/submissions/6d1b6dc7-5df2-4f64-ba59-42d821cdb09b

import Mathlib
import Definitions.hex_16.hex_50.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ArBirational_e57ed7bed4c64c7a
import Definitions.hex_9c.hex_a9.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__EqOfIsometricTrivShift_3fe2b75811f752db
import Definitions.hex_5d.hex_be.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RingKrullDimIntegers
import Definitions.hex_99.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RatIsom
import Definitions.hex_c4.hex_71.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RingKrullDimLeOfIsAlgebraic
import Definitions.hex_25.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SumLogEmbeddingAddFinsumLogAdicAbvEqZero
import Definitions.hex_90.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GenericallySmoothModelStatement
import Definitions.hex_15.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RationalIsometryIsometricStatement
import Definitions.hex_3e.hex_90.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CombPowIsometricStatement
import Definitions.hex_8e.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SelfIntersectionShiftStatement
import Definitions.hex_3a.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_InducedMetricPullbackStatement
import Definitions.hex_24.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_InducedMetricPowStatement
import Definitions.hex_38.hex_06.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_InducedMetricShiftElementStatement
import Definitions.hex_a9.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_InducedMetricDifferenceLogStatement
import Definitions.hex_7a.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LogAbsoluteValueRationalStatement
import Definitions.hex_4e.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsElementHeightDifferenceStatement
import Definitions.hex_85.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RatIsomOfInducedHermitianBundlesStatement
import Definitions.hex_d0.hex_12.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ArakelovTopUnique
import Theorems.hex_a9.hex_a6.Thm_GlobalTheory_TrueGeo_ArUniq_isSelfInter_pow
import Theorems.hex_99.hex_db.Thm_Formalism_GradedWeylDivisibility_CoeffHom_pow
import Theorems.hex_65.hex_5f.Thm_GlobalTheory_Cartier_IsRegularFn_ne_zero
import Theorems.hex_93.hex_91.Thm_GlobalTheory_Cartier_IsRegularFn_pow
import Theorems.hex_1f.hex_30.Thm_GlobalTheory_ChowHt_IsChowFormCycle_ne_zero
import Theorems.hex_c2.hex_4a.Thm_GlobalTheory_HermLB_Isometric_pow
import Theorems.hex_32.hex_27.Thm_GlobalTheory_IsGenerated_pow
import Theorems.hex_44.hex_9f.Thm_GlobalTheory_ProjVar_PosCurrent_congr
import Theorems.hex_2e.hex_28.Thm_GlobalTheory_ProjVar_Var_HasVal_pow
import Theorems.hex_a2.hex_aa.Thm_GlobalTheory_ProjVar_Var_mPsh_congr
import Theorems.hex_f6.hex_3d.Thm_GlobalTheory_T_induced_metric_pow
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_61.hex_6c.Thm_ReciprocityTheory_L2DbarEstimates_LogPshAt_congr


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
open CategoryTheory AlgebraicGeometry TopologicalSpace NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.Cartier GlobalTheory.CxPts GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.HermIsom Formalism.BasicNotions
open GlobalTheory GlobalTheory.TrueGeo GlobalTheory.TrueGeo.ArUniq
variable {F : Type} [Field F] [NumberField F] {C : CxSt F} {Y : Var F} {A : Adl C Y}
variable {M : TrueGeo.Model Y} {L : HermLB M.p} {k : ℕ+} {cf : HeightOneSpectrum (𝓞 F) → ℝ} {t : ℝ}
namespace GlobalTheory.TrueGeo.ArUniq
namespace Reads
theorem _root_.solution (hE : GlobalTheory.Published.ArCalc) (h : Reads A M L k cf t) (m : ℕ+) :
    Reads A M (L.pow m) (k * m) cf t := by
  obtain ⟨hI, a, ha, ht⟩ := h
  have := M.ar.isIntegral
  refine ⟨GlobalTheory.T.induced_metric_pow F C Y A M L k m cf hI, _, isSelfInter_pow hE M.ar ha m, ?_⟩
  have hm : ((m : ℕ) : ℝ) ≠ 0 := by exact_mod_cast m.ne_zero
  have hk : ((k : ℕ) : ℝ) ≠ 0 := by exact_mod_cast k.ne_zero
  have hn : ((A.n : ℕ) : ℝ) ≠ 0 := by exact_mod_cast A.n.ne_zero
  rw [ht, PNat.mul_coe, Nat.cast_mul]
  congr 2
  rw [mul_right_comm, mul_pow _ ((m : ℕ) : ℝ)]
  field_simp
end Reads
end GlobalTheory.TrueGeo.ArUniq
