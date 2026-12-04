-- Prove2me | Definitions.hex_50.hex_1a.Def_GroundTheory_GlobalFields_ComplexMultiplication_HilbertClassFieldModels
-- name    : GroundTheory_GlobalFields_ComplexMultiplication_HilbertClassFieldModels
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-04T16:01:22.215908+00:00
-- url     : https://prove2.me/theorems/501ad7ec-05cf-5b03-8379-59033c82329b
-- title:
--   Hilbert Class Field Models
-- statement:
--   Definitions and structural lemmas for Hilbert Class Field Models, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ComplexMultiplication/HilbertClassFieldModels.lean

import Mathlib
import Definitions.hex_d4.hex_29.Def_GroundTheory_GlobalFields_ComplexMultiplication_FrobeniusAtPrimes
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
namespace GroundTheory.Global
namespace Elliptic
noncomputable section
open NumberField Module WeierstrassCurve GroundTheory.Arith.Abelian IntermediateField Polynomial
open scoped nonZeroDivisors
section Galois
end Galois
section Models
variable {K : Type} [Field K] [NumberField K] [Algebra K ℂ]
variable (hK : finrank ℚ K = 2) [IsTotallyComplex K]
end Models
end
end Elliptic
end GroundTheory.Global


