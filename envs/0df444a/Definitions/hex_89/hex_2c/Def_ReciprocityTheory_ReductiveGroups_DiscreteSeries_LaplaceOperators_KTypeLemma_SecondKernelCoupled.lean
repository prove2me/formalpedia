-- Prove2me | Definitions.hex_89.hex_2c.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_KTypeLemma_SecondKernelCoupled
-- name    : ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_KTypeLemma_SecondKernelCoupled
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-30T16:18:44.820252+00:00
-- url     : https://prove2.me/theorems/892cb550-833f-5791-988d-ea0ae141686b
-- title:
--   Second Kernel Coupled
-- statement:
--   Definitions and structural lemmas for Second Kernel Coupled, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/KTypeLemma/SecondKernelCoupled.lean

import Definitions.hex_b0.hex_df.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_KTypeLemma_QuotientHighestWeightTensorStandard
import Definitions.hex_76.hex_c1.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_BochnerInequality_CasimirGapAtNoncompactWeight
import Definitions.hex_a6.hex_81.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_AnalyticVectors_Unitary
import Definitions.hex_4f.hex_dc.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_KTypeLemma_InnerCompactWordActionAdjoint
import Definitions.hex_bc.hex_0e.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_KTypeLemma_DatumLinkStd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
namespace ReciprocityTheory.ChartRestriction.DS.Lap.LemK
open ReciprocityTheory.ChartRestriction.DS
section Irr
variable {n : ℕ} {X : Type*} [AddCommGroup X] [Module ℂ X] {ε : Fin n → Bool}
  {A : Fin n → Fin n → Module.End ℂ X}
def k2cS (μ : Fin n → ℝ) : ℝ := ∑ k ∈ range (n + 1), kirrPs k μ
def k2cT (A : Fin n → Fin n → Module.End ℂ X) : Module.End ℂ X := ∑ k ∈ range (n + 1), kirrH A k
end Irr
section Main
end Main
end ReciprocityTheory.ChartRestriction.DS.Lap.LemK


