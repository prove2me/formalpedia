-- Prove2me | Definitions.hex_e3.hex_df.Def_CompanionTheory_AutomorphicTheory_ZuckermanCommutation_ZuckermanFunctors_DecompositionOfInjective
-- name    : CompanionTheory_AutomorphicTheory_ZuckermanCommutation_ZuckermanFunctors_DecompositionOfInjective
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T13:08:25.05188+00:00
-- url     : https://prove2.me/theorems/e3df6c1e-130e-5b1c-98c6-d29f1b18849d
-- title:
--   Decomposition Of Injective
-- statement:
--   Definitions and structural lemmas for Decomposition Of Injective, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/ZuckermanCommutation/ZuckermanFunctors/DecompositionOfInjective.lean

import Definitions.hex_a2.hex_65.Def_CompanionTheory_AutomorphicTheory_ZuckermanCommutation_ZuckermanFunctors_IsSimpleFam
import Definitions.hex_51.hex_4f.Def_CompanionTheory_AutomorphicTheory_PieriRules_PieriDegreeBounds_IsFRepDualStandardUnitaryRep
import Definitions.hex_b2.hex_a5.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HighestWeightUniqueness_HpkMulMulHpkApply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset
open scoped ContDiff
noncomputable section
namespace CompanionTheory.Zuck
open BranchingSupport Formalism.FourierDecayAlt Formalism.FourierDecayAlt.ThreeDimData
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
end CompanionTheory.Zuck
end


