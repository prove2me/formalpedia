-- Prove2me | Definitions.hex_c9.hex_a4.Def_Formalism_LocalToGlobal_CyclotomicLocalNorms_AddValuationAlgebraMapPadicIntUnitEqZero
-- name    : Formalism_LocalToGlobal_CyclotomicLocalNorms_AddValuationAlgebraMapPadicIntUnitEqZero
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-27T19:31:22.539193+00:00
-- url     : https://prove2.me/theorems/c9a4298c-5570-53a7-b743-8c243ffa3455
-- title:
--   Add Valuation Algebra Map Padic Int Unit Eq Zero
-- statement:
--   Definitions and structural lemmas for Add Valuation Algebra Map Padic Int Unit Eq Zero, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CyclotomicLocalNorms/AddValuationAlgebraMapPadicIntUnitEqZero.lean

import Mathlib
import Definitions.hex_dd.hex_21.Def_Formalism_LocalToGlobal_CyclotomicLocalNorms_FiniteDimensionalUnramifiedSubfield
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.L2.LocGap.Gal
open Formalism.BasicNotions Formalism.BasicNotions.Loc ReciprocityTheory.DiscreteGroups Filter Topology
open scoped Classical
variable {l : ℕ} [Fact l.Prime]
section W
variable {LL : FinExt l}
end W
end Formalism.L2.LocGap.Gal


