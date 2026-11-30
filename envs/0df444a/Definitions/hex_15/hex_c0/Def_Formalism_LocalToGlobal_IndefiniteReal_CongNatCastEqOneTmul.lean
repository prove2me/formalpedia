-- Prove2me | Definitions.hex_15.hex_c0.Def_Formalism_LocalToGlobal_IndefiniteReal_CongNatCastEqOneTmul
-- name    : Formalism_LocalToGlobal_IndefiniteReal_CongNatCastEqOneTmul
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T16:01:21.654315+00:00
-- url     : https://prove2.me/theorems/15c007ff-6c4b-58ea-854d-574311d8c0ac
-- title:
--   Cong Nat Cast Eq One Tmul
-- statement:
--   Definitions and structural lemmas for Cong Nat Cast Eq One Tmul, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/CongNatCastEqOneTmul.lean

import Definitions.hex_0a.hex_9b.Def_Formalism_LocalToGlobal_IndefiniteReal_PrincipalLevelFrame
import Definitions.hex_04.hex_38.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Levelaf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain
open scoped TensorProduct
namespace Formalism.IndefR.principalLevelFrame
section Cong
variable {L : Type} [Field L] [NumberField L] [IsCMField L]
local notation3 "L⁺" => NumberField.maximalRealSubfield L
end Cong
end Formalism.IndefR.principalLevelFrame


