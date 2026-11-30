-- Prove2me | solution 1 for Formalism.FrobeniusOrbits.ConjReal.hcl_neg_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-24T13:56:16.211161+00:00
-- url     : https://prove2.me/submissions/2adc6606-757e-4746-b2ac-579f4141d27b

import Mathlib
import Definitions.hex_7d.hex_df.Def_Formalism_FrobeniusOrbits_Statement
import Definitions.hex_93.hex_66.Def_Formalism_TameInertiaTowers_TowerFieldFoundations
import Definitions.hex_34.hex_7c.Def_Formalism_TameInertiaTowers_CentralOrderTwo_ConjEqInvOfPowEqOne
import Definitions.hex_db.hex_52.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_JumpSets
import Definitions.hex_6a.hex_d7.Def_Formalism_FrobeniusOrbits_FrobeniusOrbitsProofs_ConjReal

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IntermediateField
noncomputable section
open Formalism Formalism.FrobeniusOrbits
open Formalism.TwoAdicCyclotomicDecomposition
open Formalism.FrobeniusOrbits.ConjReal
variable {e q d : ℕ} {L : Type} [Field L] [NumberField L] {ζ a b : L}
namespace Formalism.FrobeniusOrbits.ConjReal
theorem _root_.solution (e : ℕ) : hcl e (-1) = 1 := by
  unfold hcl
  rw [QuotientGroup.eq_one_iff]
  exact Subgroup.mem_zpowers _
end Formalism.FrobeniusOrbits.ConjReal
