-- Prove2me | Definitions.hex_d0.hex_96.Def_Formalism_LocalToGlobal_HermitianColumns_TiedQCHost
-- name    : Formalism_LocalToGlobal_HermitianColumns_TiedQCHost
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-28T11:32:35.573507+00:00
-- url     : https://prove2.me/theorems/d0968abc-4035-57ec-954c-f89865b8fc1c
-- title:
--   Tied QCHost
-- statement:
--   Definitions and structural lemmas for Tied QCHost, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/HermitianColumns/TiedQCHost.lean

import Definitions.hex_e0.hex_26.Def_Formalism_LocalToGlobal_HermitianColumns_TiedQC
import Definitions.hex_6b.hex_1b.Def_Formalism_LocalToGlobal_UnitaryNorms_CharDiv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions
namespace Formalism.L2.Herm
abbrev TwistedCharacterData {D : D7} {C : Formalism.L2.Host.CharFrame D} {nch : NChoice D} (Tp : Formalism.L2.Host.TupTied D C nch) : Type 1 :=
  TwChTied D (fun μ v => Tp.InQ' μ v)
end Formalism.L2.Herm
end


