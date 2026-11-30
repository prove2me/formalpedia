-- Prove2me | Definitions.hex_db.hex_75.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_HermitianMeasures_MuSHaar
-- name    : ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_HermitianMeasures_MuSHaar
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-28T11:06:19.684929+00:00
-- url     : https://prove2.me/theorems/db75d89e-d89d-5c08-9508-1c850d9613a0
-- title:
--   Mu SHaar
-- statement:
--   Definitions and structural lemmas for Mu SHaar, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/MultiplicityOne/HermitianMeasures/MuSHaar.lean

import Definitions.hex_85.hex_47.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_HermitianMeasures_OrbitIntegralAbsConvergent
import Definitions.hex_b8.hex_f7.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_JHaarSF
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
open scoped NNReal
namespace ReciprocityTheory.ChartRestriction.DS.Mult1.S0
open Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B
def MuSHaar : Prop :=
  ∀ (k r : ℕ) (z : Fin (2 * r + k + 1) → ℂ) (μW μN : Measure (Mt k r)), inWb k r z → 0 < Tz k r z →
    Formalism.MainNotions.S.IsHaarOn (UWset k r z) μW → Formalism.MainNotions.S.IsHaarOn (Nset k r) μN →
    Formalism.MainNotions.S.IsHaarOn (Sset k r z) (muSL μW μN) ∧
      ∀ μS : Measure (Mt k r), Formalism.MainNotions.S.IsHaarOn (Sset k r z) μS → ∃ c : ℝ≥0, c ≠ 0 ∧ μS = c • muSL μW μN
end ReciprocityTheory.ChartRestriction.DS.Mult1.S0


