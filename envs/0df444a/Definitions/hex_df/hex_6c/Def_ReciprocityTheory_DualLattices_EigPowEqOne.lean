-- Prove2me | Definitions.hex_df.hex_6c.Def_ReciprocityTheory_DualLattices_EigPowEqOne
-- name    : ReciprocityTheory_DualLattices_EigPowEqOne
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-11-23T15:26:06.810147+00:00
-- url     : https://prove2.me/theorems/df6c91b9-830a-4b14-a42f-b866fa73b01e
-- title:
--   Eig Pow Eq One
-- statement:
--   Definitions and structural lemmas for Eig Pow Eq One, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/DualLattices/EigPowEqOne.lean

import Definitions.hex_e9.hex_16.Def_ReciprocityTheory_DualLattices_IsUnitOfNotMem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Matrix
namespace ReciprocityTheory.PGsh.Up.FrobeniusGroupField
variable {C : Type} [Field C] {v : Valuation C NNReal} {R : Type} [CommRing R] [Algebra R C]
end ReciprocityTheory.PGsh.Up.FrobeniusGroupField


