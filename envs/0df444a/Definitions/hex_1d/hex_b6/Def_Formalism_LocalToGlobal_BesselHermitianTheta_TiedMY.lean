-- Prove2me | Definitions.hex_1d.hex_b6.Def_Formalism_LocalToGlobal_BesselHermitianTheta_TiedMY
-- name    : Formalism_LocalToGlobal_BesselHermitianTheta_TiedMY
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-28T12:11:16.683049+00:00
-- url     : https://prove2.me/theorems/1db62e02-3b35-4e55-90cc-efdff13aaa92
-- title:
--   Tied MY
-- statement:
--   Definitions and structural lemmas for Tied MY, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/BesselHermitianTheta/TiedMY.lean

import Definitions.hex_e7.hex_7c.Def_Formalism_LocalToGlobal_BesselHermitianTheta_MinfDensity
import Definitions.hex_aa.hex_52.Def_Formalism_LocalRingCardinality_DataDIV
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH
namespace Formalism.L2.Theta
def ThetaDivisorCompatibility {D : D7} (X : ThetaX D) (Z : DivX D) : Prop :=
  @ThetaX.TieMY D X Z.QPl Z.finQ Z.qv
end Formalism.L2.Theta
end


