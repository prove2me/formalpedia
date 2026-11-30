-- Prove2me | Definitions.hex_2f.hex_76.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_HaarVolumes_ContinuousMatrixExpCompact
-- name    : ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_HaarVolumes_ContinuousMatrixExpCompact
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-30T15:30:52.832664+00:00
-- url     : https://prove2.me/theorems/2f76eb01-9d9c-5ab5-ad0a-bc0a289eb06a
-- title:
--   Continuous Matrix Exp Compact
-- statement:
--   Definitions and structural lemmas for Continuous Matrix Exp Compact, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/FormalDegree/HaarVolumes/ContinuousMatrixExpCompact.lean

import Definitions.hex_60.hex_e7.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_HaarVolumes_KdMeasImageProd
import Definitions.hex_a7.hex_85.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_IntMuCD
import Definitions.hex_fd.hex_42.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_AnalyticVectors_ConjTransposeEqOfInG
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
open ReciprocityTheory.ChartRestriction.DS.S7
variable {n : ℕ}
def expCompactMatrix {ε : Fin n → Bool} (w : KCo ε) : Fin n → Fin n → ℂ :=
  (NormedSpace.exp (kMat w) : Matrix (Fin n) (Fin n) ℂ)
def expImageOfCompact {ε : Fin n → Bool} (B : Set (KCo ε)) : Set (KG ε) :=
  {k | ∃ w ∈ B, toMK k = NormedSpace.exp (kMat w)}
def compactToMatrixEntries (ε : Fin n → Bool) : KG ε → (Fin n → Fin n → ℂ) := fun k => toMK k
end ReciprocityTheory.ChartRestriction.DS


