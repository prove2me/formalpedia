-- Prove2me | Definitions.hex_4b.hex_8f.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_WeightedB
-- name    : ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_WeightedB
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-30T16:41:39.958201+00:00
-- url     : https://prove2.me/theorems/4b8f4896-7e87-5d11-a326-dbdfcd98bb50
-- title:
--   Weighted B
-- statement:
--   Definitions and structural lemmas for Weighted B, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/TensorRepresentations/WeightedB.lean

import Definitions.hex_29.hex_6f.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_WeightedA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Matrix MeasureTheory
namespace ReciprocityTheory.ChartRestriction.DS
variable {n : ℕ} {ε : Fin n → Bool}
variable {lam : Fin n → ℝ} {T : S7.KType ε (lowK ε lam)} {Ψ : Matrix (Fin n) (Fin n) ℂ → (T.V →L[ℂ] T.V)}
  {v₀ : T.V}
end ReciprocityTheory.ChartRestriction.DS


