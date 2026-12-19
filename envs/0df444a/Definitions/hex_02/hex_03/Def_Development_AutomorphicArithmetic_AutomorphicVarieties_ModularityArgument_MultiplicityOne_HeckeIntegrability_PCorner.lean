-- Prove2me | Definitions.hex_02.hex_03.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_MultiplicityOne_HeckeIntegrability_PCorner
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_MultiplicityOne_HeckeIntegrability_PCorner
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-19T02:18:26.374329+00:00
-- url     : https://prove2.me/theorems/0203ecfe-2419-57af-8ace-fb2180113c14
-- title:
--   PCorner
-- statement:
--   Definitions and structural lemmas for PCorner, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/MultiplicityOne/HeckeIntegrability/PCorner.lean

import Definitions.hex_b1.hex_d4.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_MultiplicityOne_HeckeIntegrability_LevelTrAAlt
import Definitions.hex_0e.hex_01.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_TraceFormula_GlobalTraceComparison_AutomorphicRepresentations_PiTermEqTraceSumOfDegreeFourTest
import Definitions.hex_e0.hex_d2.Def_Development_DiscreteGroups_PiInvariants_CompactSupportTwists_TraceUnique
import Theorems.hex_09.hex_37.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_FieldEq_s

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperTheory.V.Z.Tf.GlobalTraceComparison.Pi UpperTheory.V.Z.Mult.Pi
namespace UpperTheory.V.Z.Mult.Pi.Cn
variable {R : Type} [Ring R] [Algebra ℂ R]
def Good (s : Set R) (e : R) : Prop :=
  e ∈ Algebra.adjoin ℂ s ∧ e * e = e ∧ ∀ x ∈ Algebra.adjoin ℂ s, ∃ c : ℂ, e * x * e = c • e
end UpperTheory.V.Z.Mult.Pi.Cn


