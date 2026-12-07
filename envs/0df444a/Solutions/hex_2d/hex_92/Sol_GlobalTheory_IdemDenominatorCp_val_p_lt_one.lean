-- Prove2me | solution 1 for GlobalTheory.IdemDenominatorCp.val_p_lt_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T10:01:06.458559+00:00
-- url     : https://prove2.me/submissions/6cf6d437-ca36-4dbc-bfd5-40c229d424ee

import Mathlib
import Definitions.hex_eb.hex_26.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsLatBasisHtLatIffSpanEq
import Definitions.hex_1a.hex_80.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_IdemEvalAndDualDiffIff
import Definitions.hex_59.hex_90.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ValuesOfDiscrFormula
import Definitions.hex_69.hex_4c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_DiscriminantEstimates_DiscriminantTheorems_TBIdemDen
import Definitions.hex_7c.hex_4f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_PadicValNatAbsNormEqZero
import Definitions.hex_14.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PadicDiscriminantDualBasisBound
import Theorems.hex_0c.hex_67.Thm_GlobalTheory_ChowHt_IsChowFormInt_pos
import Theorems.hex_a5.hex_be.Thm_GlobalTheory_CompHt_IsImageDeg_pos
import Theorems.hex_d5.hex_1f.Thm_GlobalTheory_PadicComplexHost_isAdicComplete
import Theorems.hex_18.hex_1a.Thm_GlobalTheory_PadicComplexHost_mem_iff_norm
import Theorems.hex_ae.hex_fc.Thm_GlobalTheory_PadicComplexHost_norm_p
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open NumberField IsDedekindDomain
open scoped CategoryTheory.Obj CategoryTheory.MonObj TensorProduct NNReal
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Pdiv ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Formalism.L2.Pj GlobalTheory.HTLat GlobalTheory.EigenSplit GlobalTheory.Frames GlobalTheory.AllWt GlobalTheory.CompHt
attribute [local instance] Over.cartesianMonoidalCategory
attribute [local instance] algPadicInt algPadicField towerPadic factPadic GlobalTheory.PadicComplexHost.isAdicComplete
open Classical
open GlobalTheory GlobalTheory.IdemDenominatorCp
open GlobalTheory.IndefiniteRowSideFullHecke.IntegralPartDecomposition GlobalTheory.IdemCompare
namespace GlobalTheory.IdemDenominatorCp
theorem _root_.solution (p : ℕ) [hp : Fact p.Prime] :
    (𝓞_ℂ_[p]).valuation (p : ℂ_[p]) < 1 := by
  by_contra h
  push_neg at h
  have hp0 : (p : ℂ_[p]) ≠ 0 := by
    intro h0
    have := GlobalTheory.PadicComplexHost.norm_p p
    rw [h0, norm_zero] at this
    have : (0 : ℝ) < (p : ℝ)⁻¹ := inv_pos.2 (by exact_mod_cast hp.out.pos)
    linarith
  have h1 : (𝓞_ℂ_[p]).valuation ((p : ℂ_[p])⁻¹) ≤ 1 := by
    rw [map_inv₀]
    exact inv_le_one_of_one_le₀ h
  have h2 := ((𝓞_ℂ_[p]).valuation_le_one_iff _).1 h1
  rw [GlobalTheory.PadicComplexHost.mem_iff_norm, norm_inv, GlobalTheory.PadicComplexHost.norm_p, inv_inv] at h2
  have : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
  linarith
end GlobalTheory.IdemDenominatorCp
