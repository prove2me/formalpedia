-- Prove2me | Definitions.hex_12.hex_47.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_FiniteExtensionTopology_AddPreservesExpCongruence
-- name    : Formalism_PeriodIntegrals_UnitaryGroupMassFormula_FiniteExtensionTopology_AddPreservesExpCongruence
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-27T20:45:35.600506+00:00
-- url     : https://prove2.me/theorems/1247d8b6-ba4f-40e6-bbcb-decf36e582aa
-- title:
--   Add Preserves Exp Congruence
-- statement:
--   Definitions and structural lemmas for Add Preserves Exp Congruence, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/FiniteExtensionTopology/AddPreservesExpCongruence.lean

import Definitions.hex_3b.hex_7f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_FiniteExtensionTopology_Imports
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace PI.UnitaryGroupMassFormula.FinExtTop
open PI.FinExtTop Topology Filter
section
variable {O' : Type} [CommRing O'] [IsDomain O'] [IsDiscreteValuationRing O']
def fracB (ϖ : O') (i : ℕ) : Submodule O' (FractionRing O') :=
  Submodule.span O' {algebraMap O' (FractionRing O') (ϖ ^ i)}
end
end PI.UnitaryGroupMassFormula.FinExtTop


