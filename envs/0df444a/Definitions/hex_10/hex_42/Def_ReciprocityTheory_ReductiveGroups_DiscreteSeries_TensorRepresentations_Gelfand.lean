-- Prove2me | Definitions.hex_10.hex_42.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_Gelfand
-- name    : ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_Gelfand
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-11-23T00:32:12.916971+00:00
-- url     : https://prove2.me/theorems/10427c46-f4e2-45b7-94da-73949ddbe763
-- title:
--   Gelfand
-- statement:
--   Definitions and structural lemmas for Gelfand, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/TensorRepresentations/Gelfand.lean

import Definitions.hex_42.hex_82.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_IsInfUnitary
import Definitions.hex_07.hex_56.Def_Lemmata_MiscLemmasP_Imports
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
variable {n : ℕ} {M : Type*} [AddCommGroup M] [Module ℂ M]
def ePow (E : Fin n → Fin n → Module.End ℂ M) : ℕ → Fin n → Fin n → Module.End ℂ M :=
  Bl.ThirdBlockLemmaA.goal1 E
def gelfand (E : Fin n → Fin n → Module.End ℂ M) (k : ℕ) : Module.End ℂ M :=
  ∑ a, ePow E k a a
end ReciprocityTheory.ChartRestriction.DS


