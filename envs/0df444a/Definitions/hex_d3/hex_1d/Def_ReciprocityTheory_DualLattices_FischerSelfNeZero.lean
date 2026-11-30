-- Prove2me | Definitions.hex_d3.hex_1d.Def_ReciprocityTheory_DualLattices_FischerSelfNeZero
-- name    : ReciprocityTheory_DualLattices_FischerSelfNeZero
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-11-24T04:31:30.44661+00:00
-- url     : https://prove2.me/theorems/d31d5f67-521d-414a-8f16-06a57255408a
-- title:
--   Fischer Self Ne Zero
-- statement:
--   Definitions and structural lemmas for Fischer Self Ne Zero, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/DualLattices/FischerSelfNeZero.lean

import Definitions.hex_26.hex_39.Def_ReciprocityTheory_DualLattices_WtGtRowSubstXSub
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Matrix Finset
open scoped Classical
namespace ReciprocityTheory.PGsh
variable {ν : ℕ} {ι : Type*}
end ReciprocityTheory.PGsh


