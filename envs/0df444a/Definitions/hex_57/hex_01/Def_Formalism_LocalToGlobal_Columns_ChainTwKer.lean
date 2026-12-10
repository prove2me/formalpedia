-- Prove2me | Definitions.hex_57.hex_01.Def_Formalism_LocalToGlobal_Columns_ChainTwKer
-- name    : Formalism_LocalToGlobal_Columns_ChainTwKer
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-10T06:20:05.645588+00:00
-- url     : https://prove2.me/theorems/57015ed1-eabc-58b7-b06a-fc859e76bced
-- title:
--   Chain Tw Ker
-- statement:
--   Definitions and structural lemmas for Chain Tw Ker, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ChainTwKer.lean

import Definitions.hex_7a.hex_06.Def_Formalism_LocalToGlobal_Columns_UnfoldingNonvanishingDoubleCosetHolds
import Definitions.hex_a4.hex_87.Def_Formalism_LocalToGlobal_Columns_ChainLawXiQF
import Definitions.hex_17.hex_67.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_KerHypAll
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
noncomputable section
namespace Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Ker
section TwKer
variable {X : Fields} {Pr : Primes X} {R : Ranks}
end TwKer
end Formalism.L2.Col


