-- Prove2me | Definitions.hex_2e.hex_9c.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_TransportGeo
-- name    : ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_TransportGeo
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-30T14:33:12.917232+00:00
-- url     : https://prove2.me/theorems/2e9c95b0-6c30-5c30-80c1-d6a0a0dbca35
-- title:
--   Transport Geo
-- statement:
--   Definitions and structural lemmas for Transport Geo, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/TransportGeo.lean

import Definitions.hex_90.hex_c8.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_EquivariantL2Space
import Definitions.hex_61.hex_84.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_HighestWeights_UniqueU
import Definitions.hex_a4.hex_7e.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceFoundations_NChart
import Definitions.hex_57.hex_6b.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceFoundations_IsCompactUnitaryMat
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Finset
namespace ReciprocityTheory.ChartRestriction.DS.Lap.TransportGeo
open Formalism.QuantumDeterminants ReciprocityTheory.ChartRestriction.DS.Lap.Base ReciprocityTheory.ChartRestriction.DS.Lap.Base.N
variable {k r : ℕ}
def Out (k r : ℕ) (i : Fin (2 * r + k + 1)) : Prop := i.val < r ∨ r + k < i.val
def ColStd (X : Mat k r) : Prop := ∀ j, Out k r j → X *ᵥ bvec j = bvec j
def MidM (X : Mat k r) : Prop := ∀ i j, Out k r i ∨ Out k r j → X i j = if i = j then 1 else 0
def Lev0 (X : Mat k r) : Prop := ∀ i j, levB k r j < levB k r i → X i j = 0
end ReciprocityTheory.ChartRestriction.DS.Lap.TransportGeo


