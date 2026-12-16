-- Prove2me | Definitions.hex_a9.hex_13.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeMultiplicationStableStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeMultiplicationStableStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T05:24:26.5335+00:00
-- url     : https://prove2.me/theorems/a91360b1-f7dc-5928-8f23-efb74a0907eb
-- title:
--   Lattice Multiplication Stable Statement
-- statement:
--   Definitions and structural lemmas for Lattice Multiplication Stable Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LatticeMultiplicationStableStatement.lean

import Mathlib
import Definitions.hex_4a.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeMultiplicationStable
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


