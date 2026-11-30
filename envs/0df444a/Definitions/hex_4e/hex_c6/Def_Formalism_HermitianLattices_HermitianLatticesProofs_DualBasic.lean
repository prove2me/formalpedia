-- Prove2me | Definitions.hex_4e.hex_c6.Def_Formalism_HermitianLattices_HermitianLatticesProofs_DualBasic
-- name    : Formalism_HermitianLattices_HermitianLatticesProofs_DualBasic
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-11-22T16:55:01.218214+00:00
-- url     : https://prove2.me/theorems/4ec6f0c6-6223-48f4-babf-f635d729b0ab
-- title:
--   Dual Basic
-- statement:
--   Definitions and structural lemmas for Dual Basic, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianLattices/HermitianLatticesProofs/DualBasic.lean

import Mathlib
import Definitions.hex_2a.hex_d3.Def_Formalism_HermitianLattices_StatementLat
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.HermitianLatticesTheory
section SlopeTestRemainingChoices
variable {R K V : Type*} [CommRing R] [Field K] [StarRing K] [Algebra R K]
  [AddCommGroup V] [Module K V] [Module R V] [IsScalarTower R K V]
end SlopeTestRemainingChoices
end Formalism.HermitianLatticesTheory


