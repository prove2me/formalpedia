-- Prove2me | Definitions.hex_44.hex_16.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_FockWeights
-- name    : ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_FockWeights
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-29T15:09:23.647002+00:00
-- url     : https://prove2.me/theorems/441652de-7324-5784-b1a0-1780ce9386ec
-- title:
--   Fock Weights
-- statement:
--   Definitions and structural lemmas for Fock Weights, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/TensorRepresentations/FockWeights.lean

import Definitions.hex_f4.hex_7b.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_DSymmHypsInhabited
import Definitions.hex_8c.hex_29.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_LowFock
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
namespace ReciprocityTheory.ChartRestriction.DS
variable {n : ℕ}
def physFock (ε : Fin n → Bool) : Submodule ℂ (Fock n) :=
  ⨅ i : Fin n, ⨅ a : Fin n, ⨅ (_ : ¬ (ε i = true ∧ ε a = false)), LinearMap.ker (cmFock i a)
section
variable {W : Type*} [AddCommGroup W] [Module ℂ W]
def khwSub (ε : Fin n → Bool) (F : Fin n → Fin n → Module.End ℂ W) (γ : Fin n → ℝ) : Submodule ℂ W :=
  (⨅ a, LinearMap.ker (F a a - ((γ a : ℝ) : ℂ) • (1 : Module.End ℂ W))) ⊓
    ⨅ a, ⨅ b, ⨅ (_ : a < b ∧ ε a = ε b), LinearMap.ker (F a b)
end
end ReciprocityTheory.ChartRestriction.DS


