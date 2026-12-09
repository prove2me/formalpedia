-- Prove2me | Definitions.hex_2e.hex_35.Def_Formalism_LocalToGlobal_Columns_CqCard
-- name    : Formalism_LocalToGlobal_Columns_CqCard
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-09T20:52:01.268279+00:00
-- url     : https://prove2.me/theorems/2e35c943-4262-50e7-824f-2d055520a83e
-- title:
--   Cq Card
-- statement:
--   Definitions and structural lemmas for Cq Card, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/CqCard.lean

import Definitions.hex_cd.hex_06.Def_Formalism_LocalToGlobal_Columns_ReductionColumnStandardBasis
import Definitions.hex_7b.hex_67.Def_Formalism_LocalToGlobal_Columns_UnfoldingPhiCompLeftUnipotentSource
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
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV
end Formalism.L2.Col


