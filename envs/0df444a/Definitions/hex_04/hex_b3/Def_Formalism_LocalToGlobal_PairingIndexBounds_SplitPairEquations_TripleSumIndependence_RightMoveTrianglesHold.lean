-- Prove2me | Definitions.hex_04.hex_b3.Def_Formalism_LocalToGlobal_PairingIndexBounds_SplitPairEquations_TripleSumIndependence_RightMoveTrianglesHold
-- name    : Formalism_LocalToGlobal_PairingIndexBounds_SplitPairEquations_TripleSumIndependence_RightMoveTrianglesHold
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-04T00:33:40.568474+00:00
-- url     : https://prove2.me/theorems/04b39eaa-1145-58f4-a07e-d8f0733e26aa
-- title:
--   Right Move Triangles Hold
-- statement:
--   Definitions and structural lemmas for Right Move Triangles Hold, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/SplitPairEquations/TripleSumIndependence/RightMoveTrianglesHold.lean

import Definitions.hex_48.hex_4a.Def_Formalism_LocalToGlobal_PairingIndexBounds_SplitPairEquations_TripleSumIndependence_RowSwApply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators ComplexConjugate
open NumberField Formalism.BasicNotions Classical
namespace Formalism.L2.PairingIndexBounds.Eq.Mu
open Formalism.MainNotions Formalism.L2.Th1.H Formalism.L2.PairingIndexBounds.Eq
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
variable {cc : Ideal (𝓞 D.host.K)} {δ : ℂ}
end Formalism.L2.PairingIndexBounds.Eq.Mu


