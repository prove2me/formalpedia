-- Prove2me | Definitions.hex_8d.hex_a5.Def_ReciprocityTheory_DualLattices_EigenLengthProductStatementHolds
-- name    : ReciprocityTheory_DualLattices_EigenLengthProductStatementHolds
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-11-23T15:26:29.286633+00:00
-- url     : https://prove2.me/theorems/8da5049b-871f-4070-9ec7-aac5cf3bf03e
-- title:
--   Eigen Length Product Statement Holds
-- statement:
--   Definitions and structural lemmas for Eigen Length Product Statement Holds, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/DualLattices/EigenLengthProductStatementHolds.lean

import Definitions.hex_c0.hex_27.Def_ReciprocityTheory_DualLattices_EigenLengthFrobeniusStatement
import Definitions.hex_fd.hex_42.Def_ReciprocityTheory_DualLattices_UpSmith
import Definitions.hex_90.hex_25.Def_ReciprocityTheory_DualLattices_ProdDvdOfIso
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
namespace ReciprocityTheory.PGsh.Up
namespace Tot
section len
variable {C : Type} [Field C] {v : Valuation C NNReal} {R : Type} [CommRing R] [Algebra R C]
end len
variable {R : Type} [CommRing R]
end Tot
end ReciprocityTheory.PGsh.Up


