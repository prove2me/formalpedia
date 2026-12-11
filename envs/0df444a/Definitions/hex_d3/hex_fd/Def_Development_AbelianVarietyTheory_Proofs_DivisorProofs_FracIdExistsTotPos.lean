-- Prove2me | Definitions.hex_d3.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FracIdExistsTotPos
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_FracIdExistsTotPos
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-11T18:52:52.707011+00:00
-- url     : https://prove2.me/theorems/d3fd68c0-8ad8-54ea-82e8-d00d5e58ea11
-- title:
--   Frac Id Exists Tot Pos
-- statement:
--   Definitions and structural lemmas for Frac Id Exists Tot Pos, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FracIdExistsTotPos.lean

import Mathlib
import Definitions.hex_be.hex_e2.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__HilbertKodairaSpencer_8676c4eff2219fde
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory
  CartesianMonoidalCategory MonObj TensorProduct NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.RealMult
open scoped nonZeroDivisors
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory.RealMult
end GlobalTheory.RealMult


