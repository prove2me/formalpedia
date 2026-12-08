-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.IwJac.StepIdx.maximalIdeal_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-08T01:17:18.039974+00:00
-- url     : https://prove2.me/submissions/80c8ed00-1ca6-405c-aa16-3809fd477a95

import Mathlib
import Definitions.hex_94.hex_a3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DiagPairs
import Definitions.hex_4d.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MeasureCballZpow
import Definitions.hex_48.hex_74.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiltrationRelIndexEqResidueCardPow
import Theorems.hex_1d.hex_c1.Thm_GlobalTheory_CompanionTheory_IwJac_StepIdx_val_le_of_lt_one
import Theorems.hex_ba.hex_76.Thm_GlobalTheory_IndefiniteRowSideFullHecke_WordMatrixSeminorms_ThetaGrowth_at


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL Matrix ValuativeRel GlobalTheory.CompanionTheory.IwJac
open scoped Classical
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.IwJac GlobalTheory.CompanionTheory.IwJac.StepIdx
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {n : ℕ}
namespace GlobalTheory.CompanionTheory.IwJac.StepIdx
theorem _root_.solution {ϖ : kˣ} (h : ord k ϖ = 1) :
    IsLocalRing.maximalIdeal 𝒪[k] = Ideal.span {om ϖ h} := by
  ext a
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff,
    (Valuation.integer.integers (valuation k)).isUnit_iff_valuation_eq_one, Ideal.mem_span_singleton]
  have h1 := om_pow_dvd_iff h a 1
  rw [pow_one, pow_one] at h1
  rw [h1]
  constructor
  · intro ha
    exact val_le_of_lt_one h (lt_of_le_of_ne a.2 ha)
  · intro ha
    exact (lt_of_le_of_lt ha (val_lt_one h)).ne
end GlobalTheory.CompanionTheory.IwJac.StepIdx
