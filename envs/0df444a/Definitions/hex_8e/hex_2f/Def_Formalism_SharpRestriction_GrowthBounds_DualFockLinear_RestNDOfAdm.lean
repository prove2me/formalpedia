-- Prove2me | Definitions.hex_8e.hex_2f.Def_Formalism_SharpRestriction_GrowthBounds_DualFockLinear_RestNDOfAdm
-- name    : Formalism_SharpRestriction_GrowthBounds_DualFockLinear_RestNDOfAdm
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-08T00:17:28.028084+00:00
-- url     : https://prove2.me/theorems/8e2fc49f-342e-5f1b-85b9-6bc7ad6f1d7a
-- title:
--   Rest NDOf Adm
-- statement:
--   Definitions and structural lemmas for Rest NDOf Adm, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DualFockLinear/RestNDOfAdm.lean

import Definitions.hex_2d.hex_14.Def_Formalism_SharpRestriction_GrowthBounds_DualFockLinear_NormalDegreeZeroMul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Classical
namespace Formalism.MainNotions.TestSideCounting
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.SourceCleaning Formalism.MainNotions.Pf14 Formalism.MainNotions.G.WittFrameLocaliserOrders
open Formalism.L2.G.Model (Lin)
end Formalism.MainNotions.TestSideCounting


