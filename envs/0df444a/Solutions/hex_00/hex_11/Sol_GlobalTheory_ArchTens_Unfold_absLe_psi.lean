-- Prove2me | solution 1 for GlobalTheory.ArchTens.Unfold.absLe_psi
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T18:29:48.445152+00:00
-- url     : https://prove2.me/submissions/e1456102-0dbd-4e3f-9094-a00c5f5364b9

import Mathlib
import Definitions.hex_a2.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PlaceSzNonneg
import Definitions.hex_f9.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteCoefficientBound
import Definitions.hex_e7.hex_17.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FlatIntegrandFlippedTensorLocallyConstantCompact
import Definitions.hex_f6.hex_43.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IntegralUnfoldingVariablesMemFieldRange
import Definitions.hex_c1.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicScalarBase
import Definitions.hex_af.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DataBoundOfHalfFlip
import Theorems.hex_f8.hex_3a.Thm_GlobalTheory_ArchTens_Unfold_exists_pow_eq_one
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_14.hex_07.Thm_Formalism_L2_Col_UnipMod_exists_pow_eq_one
import Theorems.hex_c3.hex_20.Thm_Formalism_L2_DIV_Inst_norm_one
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_d1.hex_bd.Thm_Formalism_L2_Th1_A_IsDer_map_one
import Theorems.hex_6d.hex_02.Thm_Formalism_L2_Th1_A_IsDer_map_pow
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_13.hex_16.Thm_GlobalTheory_Mem_Th_RecFun_RowIsom_injective
import Theorems.hex_a3.hex_0d.Thm_GlobalTheory_MulSplit_Descends_injective
import Theorems.hex_f9.hex_06.Thm_GlobalTheory_NormSum_Pair_norm_nonneg


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory ValuativeRel Matrix
noncomputable section
open GlobalTheory GlobalTheory.ArchTens GlobalTheory.ArchTens.Unfold
open GlobalTheory.SplitWeil GlobalTheory.SplitFlip GlobalTheory.RootEx GlobalTheory.FunObj GlobalTheory.SumSize Formalism.BasicNotions
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace GlobalTheory.ArchTens.Unfold
theorem _root_.solution {D : D7} (σ : D.what₂.LL →+* ℂ) {ψ : AddChar k Circle} (hψ : HasConductor ψ 1) (a : k)
    (h : (ψ a : ℂ) ∈ Set.range D.what₂.embLL) : AbsLe σ (ψ (-a) : ℂ) 0 := by
  obtain ⟨c, hc⟩ := h
  obtain ⟨n, hn, h1⟩ := exists_pow_eq_one hψ a
  have h2 : c ^ n = 1 := D.what₂.embLL.injective (by rw [map_pow, hc, map_one, ← Circle.coe_pow, h1, Circle.coe_one])
  have h3 : ‖σ c‖ = 1 := by
    have : ‖σ c‖ ^ n = 1 := by rw [← norm_pow, ← map_pow, h2, map_one, norm_one]
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) hn).1 this
  refine ⟨c⁻¹, by rw [map_inv₀, hc, AddChar.map_neg_eq_inv, Circle.coe_inv], ?_⟩
  rw [map_inv₀, norm_inv, h3, inv_one, Real.exp_zero]
end GlobalTheory.ArchTens.Unfold
