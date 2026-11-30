-- Prove2me | Definitions.hex_93.hex_b4.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_ExceptionalGroupG2_TensorProductsG2_WeightedB
-- name    : ReciprocityTheory_ReductiveGroups_DiscreteSeries_ExceptionalGroupG2_TensorProductsG2_WeightedB
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-30T16:46:50.736571+00:00
-- url     : https://prove2.me/theorems/93b4cc4f-f62a-59ac-931d-0961abd5208a
-- title:
--   Weighted B
-- statement:
--   Definitions and structural lemmas for Weighted B, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/ExceptionalGroupG2/TensorProductsG2/WeightedB.lean

import Definitions.hex_29.hex_6f.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_WeightedA
import Definitions.hex_8b.hex_25.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_ExceptionalGroupG2_StdGap
import Definitions.hex_c5.hex_03.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_ExceptionalGroupG2_ExistenceG2_AnyDec
import Definitions.hex_9f.hex_ff.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_ExceptionalGroupG2_ExistenceG2_DataGenSubIrred
import Definitions.hex_5c.hex_86.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_ExceptionalGroupG2_ExistenceG2_HasGelfandCharSigLam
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
namespace ReciprocityTheory.ChartRestriction.DS.G2
variable {n : ℕ} {ε : Fin n → Bool}
variable {lam : Fin n → ℝ} {T : S7.KType ε (lowK ε lam)} {Ψ : Matrix (Fin n) (Fin n) ℂ → (T.V →L[ℂ] T.V)}
  {v₀ : T.V}
end ReciprocityTheory.ChartRestriction.DS.G2


