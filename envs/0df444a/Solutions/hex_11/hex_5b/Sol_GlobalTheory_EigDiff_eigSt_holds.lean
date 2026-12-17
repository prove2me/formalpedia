-- Prove2me | solution 1 for GlobalTheory.EigDiff.eigSt_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T08:25:19.966822+00:00
-- url     : https://prove2.me/submissions/307b4222-c825-4097-b0a8-7949f5afcd69

import Mathlib
import Definitions.hex_fb.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InducesPl
import Definitions.hex_eb.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HodgeTatePointDualBasis
import Definitions.hex_8d.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdempotentTraceSeparatingElementStatement
import Definitions.hex_bb.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PAdicPointLinearFunctionalCmStatement
import Definitions.hex_fa.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PAdicPointTraceDualStatement
import Definitions.hex_b8.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EigenvalueStatement
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_24.hex_a2.Thm_GlobalTheory_AdicCompl_isAdicComplete
import Theorems.hex_bd.hex_4f.Thm_GlobalTheory_CompHt_htLat_psi
import Theorems.hex_fa.hex_79.Thm_GlobalTheory_HTLat_Point_smul_latTQuot_le_latT
import Theorems.hex_8b.hex_10.Thm_GlobalTheory_IndefiniteRowSideFullHecke_EpsilonPairingZeta_IsIntegers_isAdicComplete
import Theorems.hex_d5.hex_1f.Thm_GlobalTheory_PadicComplexHost_isAdicComplete
import Theorems.hex_51.hex_7e.Thm_GlobalTheory_T_idempotent_trace_separating_element
import Theorems.hex_67.hex_9a.Thm_GlobalTheory_T_p_adic_point_linear_functional_cm
import Theorems.hex_75.hex_55.Thm_GlobalTheory_T_p_adic_point_trace_dual
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2
import Theorems.hex_18.hex_1d.Thm_ReciprocityTheory_PGsh_L2_h3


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
open Formalism.L2.Pj GlobalTheory.HTLat GlobalTheory.EigenSplit GlobalTheory.AllWt GlobalTheory.CompHt GlobalTheory.DetHT
attribute [local instance] Over.cartesianMonoidalCategory
attribute [local instance] algPadicInt algPadicField towerPadic factPadic GlobalTheory.PadicComplexHost.isAdicComplete
open Classical
noncomputable section
open GlobalTheory GlobalTheory.EigDiff
namespace GlobalTheory.EigDiff
theorem _root_.solution : EigSt := by
  intro E _ _ _ _ H p _
  have hv : (Valued.v : Valuation ℂ_[p] ℝ≥0).Integers 𝓞_ℂ_[p] := Valuation.valuationSubring.integers _
  obtain ⟨δ, hδ0, hδ⟩ := GlobalTheory.T.idempotent_trace_separating_element E ℂ_[p] Valued.v 𝓞_ℂ_[p] hv
  refine ⟨δ, hδ0, ?_⟩
  intro l c _ _ Q τ w hw
  rw [htLat_psi]
  obtain ⟨⟨n, r, a, hsum⟩, hb⟩ := hδ (embAt c ℂ_[p] τ.1)
  constructor
  · intro h
    exact GlobalTheory.HTLat.Point.smul_latTQuot_le_latT Q _ δ r a hsum h
  · intro h
    obtain ⟨m, u, ℓ, e, h1, h2, h3⟩ := GlobalTheory.T.p_adic_point_linear_functional_cm Q (embAt c ℂ_[p] τ.1)
    exact GlobalTheory.T.p_adic_point_trace_dual Q _ δ hδ0 hb m u ℓ e h1 h2 h3 w hw h
end GlobalTheory.EigDiff
