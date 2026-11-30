-- Prove2me | Definitions.hex_3c.hex_a0.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_JSmooth
-- name    : ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_JSmooth
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-28T05:19:44.980826+00:00
-- url     : https://prove2.me/theorems/3ca067bc-4202-4c07-af0b-0d60c1f6499d
-- title:
--   JSmooth
-- statement:
--   Definitions and structural lemmas for JSmooth, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/MultiplicityOne/JSmooth.lean

import Definitions.hex_c7.hex_8e.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_StDiagExists
import Definitions.hex_f1.hex_84.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_UnitaryGroupStructuralFacts
import Definitions.hex_10.hex_4c.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_JSmoothB
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Filter Topology
open scoped ENNReal NNReal ComplexConjugate InnerProductSpace
namespace ReciprocityTheory.ChartRestriction.DS.Mult1.SmoothA
open Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.B2
variable {k r : ℕ}
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq]
section cf
variable {D : RealPlaceData k r Wp Wq} {X : SigData k r}
variable (D X) in

def cf (Φ Φ' : Mat k r → ℂ) : Mat k r → ℂ := mc X (V D X Φ) (V D X Φ')
def TG (Φ : Mat k r → ℂ) : Prop := ContDiff ℝ ninf Φ ∧ HasCompactSupport Φ
end cf
section decay
variable {D : RealPlaceData k r Wp Wq} {X : SigData k r}
end decay
section ck
variable {D : RealPlaceData k r Wp Wq} {X : SigData k r}
end ck
end ReciprocityTheory.ChartRestriction.DS.Mult1.SmoothA
namespace ReciprocityTheory.ChartRestriction.DS.Mult1
open Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.B2 SmoothA
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
end ReciprocityTheory.ChartRestriction.DS.Mult1


