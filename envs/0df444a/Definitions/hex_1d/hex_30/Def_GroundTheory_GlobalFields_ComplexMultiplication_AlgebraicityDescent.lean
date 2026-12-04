-- Prove2me | Definitions.hex_1d.hex_30.Def_GroundTheory_GlobalFields_ComplexMultiplication_AlgebraicityDescent
-- name    : GroundTheory_GlobalFields_ComplexMultiplication_AlgebraicityDescent
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-04T13:43:34.254483+00:00
-- url     : https://prove2.me/theorems/1d30cfe9-d676-52ba-b292-d37e273b65df
-- title:
--   Algebraicity Descent
-- statement:
--   Definitions and structural lemmas for Algebraicity Descent, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ComplexMultiplication/AlgebraicityDescent.lean

import Mathlib
import Definitions.hex_60.hex_4b.Def_GroundTheory_GlobalFields_ComplexMultiplication_AlgebraicityGalois
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Module WeierstrassCurve GroundTheory.Arith.Abelian IntermediateField Polynomial
noncomputable section
namespace GroundTheory.Global
section Descent
variable {L : Type} [Field L] [CharZero L] [Algebra L ℂ] {W W' : WeierstrassCurve L} [W.IsElliptic]
  [W'.IsElliptic]
end Descent
namespace Elliptic
variable {K : Type} [Field K] [NumberField K] [Algebra K ℂ] (hK : finrank ℚ K = 2)
  [IsTotallyComplex K]
include hK
end Elliptic
end GroundTheory.Global


