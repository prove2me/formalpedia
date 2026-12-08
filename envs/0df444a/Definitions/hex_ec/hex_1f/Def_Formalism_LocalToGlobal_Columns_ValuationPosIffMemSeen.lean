-- Prove2me | Definitions.hex_ec.hex_1f.Def_Formalism_LocalToGlobal_Columns_ValuationPosIffMemSeen
-- name    : Formalism_LocalToGlobal_Columns_ValuationPosIffMemSeen
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-08T05:57:10.648319+00:00
-- url     : https://prove2.me/theorems/ec1fec04-f207-5940-ad7c-7aab0b1c10eb
-- title:
--   Valuation Pos Iff Mem Seen
-- statement:
--   Definitions and structural lemmas for Valuation Pos Iff Mem Seen, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ValuationPosIffMemSeen.lean

import Definitions.hex_30.hex_59.Def_Formalism_LocalToGlobal_Columns_HermitianFormLastCoordinateUniformizerVectorSelf
import Definitions.hex_3b.hex_b5.Def_Formalism_LocalToGlobal_Columns_TiedLv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module Matrix
open scoped TensorProduct
noncomputable section
namespace Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.UG
attribute [local instance] Formalism.BasicNotions.Host.cmStar
section Gen
variable {X : Fields} {Pr : Primes X} (hX : X.Ok) (hPr : Pr.Ok) (u : Pr.Word)
end Gen
variable {d : ColDat} (a : ColArgs d)
end Formalism.L2.Col


