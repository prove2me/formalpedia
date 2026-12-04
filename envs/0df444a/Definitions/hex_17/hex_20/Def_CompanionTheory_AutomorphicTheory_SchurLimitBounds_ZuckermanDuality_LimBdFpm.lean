-- Prove2me | Definitions.hex_17.hex_20.Def_CompanionTheory_AutomorphicTheory_SchurLimitBounds_ZuckermanDuality_LimBdFpm
-- name    : CompanionTheory_AutomorphicTheory_SchurLimitBounds_ZuckermanDuality_LimBdFpm
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-04T14:05:36.561703+00:00
-- url     : https://prove2.me/theorems/1720b6fa-8f3c-5880-8f11-f62e82eb326d
-- title:
--   Lim Bd Fpm
-- statement:
--   Definitions and structural lemmas for Lim Bd Fpm, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/SchurLimitBounds/ZuckermanDuality/LimBdFpm.lean

import Definitions.hex_31.hex_9e.Def_CompanionTheory_AutomorphicTheory_SchurLimitBounds_ZuckermanDuality_Assemble
import Definitions.hex_b5.hex_72.Def_CompanionTheory_AutomorphicTheory_SchurLimitBounds_ZuckermanDuality_BetaAtInfinityZero
import Definitions.hex_75.hex_6e.Def_CompanionTheory_AutomorphicTheory_SchurLimitBounds_ZuckermanDuality_GeneratingFunctionPolynomial
import Definitions.hex_bd.hex_86.Def_CompanionTheory_AutomorphicTheory_KFiniteVectors_KDecay
import Definitions.hex_fa.hex_45.Def_CompanionTheory_AutomorphicTheory_ZuckermanCommutation_CapelliEigenvalues_CoefEigOfInfChar
import Definitions.hex_9f.hex_14.Def_CompanionTheory_AutomorphicTheory_ZuckermanCommutation_CapelliEigenvalues_CoefCC
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace CompanionTheory.LimBd.Main
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutBP
variable {P : M.Par} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq]
end CompanionTheory.LimBd.Main


