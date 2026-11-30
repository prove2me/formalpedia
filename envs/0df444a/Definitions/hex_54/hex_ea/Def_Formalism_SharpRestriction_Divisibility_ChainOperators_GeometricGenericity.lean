-- Prove2me | Definitions.hex_54.hex_ea.Def_Formalism_SharpRestriction_Divisibility_ChainOperators_GeometricGenericity
-- name    : Formalism_SharpRestriction_Divisibility_ChainOperators_GeometricGenericity
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-28T10:50:11.650176+00:00
-- url     : https://prove2.me/theorems/54ea6a7e-aaed-44f4-bcce-b8ed58a42e26
-- title:
--   Geometric Genericity
-- statement:
--   Definitions and structural lemmas for Geometric Genericity, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/ChainOperators/GeometricGenericity.lean

import Mathlib
import Definitions.hex_51.hex_44.Def_Formalism_SharpRestriction_Divisibility_ThetaNormsAndLinks
import Definitions.hex_64.hex_09.Def_Formalism_LocalRingCardinality_DataParams
import Definitions.hex_0c.hex_bd.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_UCardChoose
import Definitions.hex_3e.hex_1e.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_GeoProdPow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
namespace ConditionalKappaBounds.G2
open Formalism.BasicNotions Formalism.MainNotions
def UCard (D : D7) : Prop :=
  (Nat.card D.nexp.U : ℝ) = ((D.host.g 0 : ℝ) * (D.host.g 1 : ℝ)) ^ (D.R.f * (D.R.r * (D.R.r - 1) / 2))
end ConditionalKappaBounds.G2
namespace Formalism.MainNotions.DIV.GeometricGenericity
open Formalism.BasicNotions Formalism.MainNotions
end Formalism.MainNotions.DIV.GeometricGenericity


