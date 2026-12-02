-- Prove2me | Definitions.hex_4b.hex_35.Def_Formalism_LocalToGlobal_HermitianForms_TiedTwAll
-- name    : Formalism_LocalToGlobal_HermitianForms_TiedTwAll
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-02T11:22:57.450149+00:00
-- url     : https://prove2.me/theorems/4b356cb1-a342-4aae-9ea2-ab1d75072e88
-- title:
--   Tied Tw All
-- statement:
--   Definitions and structural lemmas for Tied Tw All, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/HermitianForms/TiedTwAll.lean

import Definitions.hex_57.hex_15.Def_Formalism_LocalToGlobal_HermitianForms_TiedTwSame
import Definitions.hex_38.hex_90.Def_Formalism_LocalToGlobal_HermitianForms_TiedTwJ
import Definitions.hex_d0.hex_96.Def_Formalism_LocalToGlobal_HermitianColumns_TiedQCHost
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions NumberField IsDedekindDomain Matrix Formalism.UG
namespace Formalism.L2.Forms
variable {D : D7} {inQ : D.what₂.Tup → HeightOneSpectrum (𝓞 D.host.F) → Prop}
structure TwistedColumnsCompatible {D : D7} {cf : Formalism.L2.Host.CharFrame D} {nch : NChoice D} (tp : Formalism.L2.Host.TupTied D cf nch)
    (cols : ColsTied D) (Tw : TwForms D) where
  ch : Formalism.L2.Herm.TwistedCharacterData tp
  chJ : Formalism.L2.Herm.TwChJoint ch cols.herm.base
  chM : Formalism.L2.Herm.TwChMu0 ch
  forms : TwFormsTied D Tw ch cols.forms
  lv : TwistedLevelData forms

  same : TwLvSame forms

  lvJ : TwistedJointForms ch cols.forms
end Formalism.L2.Forms
end


