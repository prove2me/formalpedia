-- Prove2me | Definitions.hex_c9.hex_b8.Def_Formalism_GL3MeanSquares_GenusMeanAsymptotics_JacobiCharacterSums_MSqTwist
-- name    : Formalism_GL3MeanSquares_GenusMeanAsymptotics_JacobiCharacterSums_MSqTwist
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-11-22T23:50:35.778813+00:00
-- url     : https://prove2.me/theorems/c9b82ec7-bd57-4906-8a04-dff92d3de00b
-- title:
--   MSq Twist
-- statement:
--   Definitions and structural lemmas for MSq Twist, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/GL3MeanSquares/GenusMeanAsymptotics/JacobiCharacterSums/MSqTwist.lean

import Mathlib
import Definitions.hex_86.hex_b4.Def_Formalism_GL3MeanSquares_GenusMeanAsymptotics_JacobiCharacterSums_MSqCount
import Definitions.hex_8a.hex_9d.Def_Formalism_GL3MeanSquares_GenusMeanAsymptotics_JacobiCharacterSums_MSqOrth
import Definitions.hex_95.hex_8e.Def_Formalism_GL3MeanSquares_GenusMeanAsymptotics_JacobiCharacterSums_MSqPage
import Definitions.hex_b0.hex_62.Def_Formalism_LandauZeroFreeBounds_LogDerivRegionChiOf
import Definitions.hex_f9.hex_3f.Def_Formalism_GL3MeanSquares_GenusMeanAsymptotics_JacobiCharacterSums_MSqTwistB
import Definitions.hex_cf.hex_0a.Def_Formalism_GL3MeanSquares_GenusMeanAsymptotics_JacobiCharacterSums_MSqTwistC
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset Classical
noncomputable section
namespace Formalism.HermitianLattices.Ext.LogarithmicIntegralBounds
open Formalism.HermitianLattices.ZeroFreeRegionGL2
end Formalism.HermitianLattices.Ext.LogarithmicIntegralBounds


