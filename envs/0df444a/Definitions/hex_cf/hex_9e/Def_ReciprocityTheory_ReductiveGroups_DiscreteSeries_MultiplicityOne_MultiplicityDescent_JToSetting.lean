-- Prove2me | Definitions.hex_cf.hex_9e.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_MultiplicityDescent_JToSetting
-- name    : ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_MultiplicityDescent_JToSetting
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-28T15:54:03.262908+00:00
-- url     : https://prove2.me/theorems/cf9e4957-2b39-5868-a3fc-1b9c4737fc6c
-- title:
--   JTo Setting
-- statement:
--   Definitions and structural lemmas for JTo Setting, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/MultiplicityOne/MultiplicityDescent/JToSetting.lean

import Definitions.hex_9f.hex_81.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_MultiplicityDescent_AdmissibleAtRealPlace
import Definitions.hex_e2.hex_a0.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_WeightedL1OfL2
import Definitions.hex_b8.hex_f7.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_JHaarSF
import Definitions.hex_e3.hex_1a.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_JDiagExists
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix
open scoped InnerProductSpace ENNReal NNReal
namespace ReciprocityTheory.ChartRestriction.DS.Mult1.Down
open ReciprocityTheory.ChartRestriction.DS.Mult1 Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.B2 ReciprocityTheory.ChartRestriction.DS.Mult1.BeEquiv ReciprocityTheory.ChartRestriction.DS.Mult1.Fold
  ReciprocityTheory.ChartRestriction.DS.Mult1.SquareIntegrabilityOnOrbit
variable {k r : ℕ}
def cj (t : Mat k r) (x : Mt k r) : Mt k r := fun i j => (t⁻¹ * Matrix.of x * t) i j
def cjP (x y : Mt k r) : Mt k r := (Matrix.of x * Matrix.of y * (Matrix.of x)⁻¹ : Mat k r)
end ReciprocityTheory.ChartRestriction.DS.Mult1.Down


