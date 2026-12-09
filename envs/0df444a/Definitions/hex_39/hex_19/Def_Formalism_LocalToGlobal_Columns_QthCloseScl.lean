-- Prove2me | Definitions.hex_39.hex_19.Def_Formalism_LocalToGlobal_Columns_QthCloseScl
-- name    : Formalism_LocalToGlobal_Columns_QthCloseScl
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-09T17:51:05.784735+00:00
-- url     : https://prove2.me/theorems/3919640c-7a8f-56c9-88e9-46dd54925c4f
-- title:
--   Qth Close Scl
-- statement:
--   Definitions and structural lemmas for Qth Close Scl, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/QthCloseScl.lean

import Definitions.hex_cd.hex_a0.Def_Formalism_LocalToGlobal_Columns_QthExistsBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
noncomputable section
namespace Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV
section Close
variable {E : Type} [Field E] [NumberField E] [StarRing E] (P : HeightOneSpectrum (𝓞 E)) (q : ℕ) (hq0 : (q : E) ≠ 0)
end Close
end Formalism.L2.Col


