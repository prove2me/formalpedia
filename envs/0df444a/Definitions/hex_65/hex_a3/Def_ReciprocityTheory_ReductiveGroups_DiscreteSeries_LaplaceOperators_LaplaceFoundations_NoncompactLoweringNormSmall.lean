-- Prove2me | Definitions.hex_65.hex_a3.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceFoundations_NoncompactLoweringNormSmall
-- name    : ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceFoundations_NoncompactLoweringNormSmall
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-30T14:32:32.169431+00:00
-- url     : https://prove2.me/theorems/65a3fd91-e68a-59cb-bbcd-b40dfdaf1a89
-- title:
--   Noncompact Lowering Norm Small
-- statement:
--   Definitions and structural lemmas for Noncompact Lowering Norm Small, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/LaplaceFoundations/NoncompactLoweringNormSmall.lean

import Definitions.hex_5e.hex_90.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceFoundations_DoubleSumDiagSplit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Matrix
open scoped InnerProductSpace
namespace ReciprocityTheory.ChartRestriction.DS.Lap.Base
open ReciprocityTheory.ChartRestriction.DS
def highestWeightBoundConst {n : ℕ} (ε : Fin n → Bool) (d Λ₀ : Fin n → ℝ) : ℝ :=
  |nsq (rho n) - nsq (rhoN ε - rhoC ε)| + 2 * ∑ a, |d a| + 2 * ∑ a, |Λ₀ a| + 1
section Datum
variable {n : ℕ} {ε : Fin n → Bool} {M : Type} [NormedAddCommGroup M] [InnerProductSpace ℂ M]
  {E : Fin n → Fin n → Module.End ℂ M} {lam : Fin n → ℝ} {w : M}
end Datum
end ReciprocityTheory.ChartRestriction.DS.Lap.Base


