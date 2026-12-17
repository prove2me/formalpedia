-- Prove2me | Definitions.hex_ff.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PointHeightWeightedFiberSum
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_PointHeightWeightedFiberSum
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T00:27:03.593276+00:00
-- url     : https://prove2.me/theorems/ffb2d9bc-dd79-598c-a08c-efe7f01e0956
-- title:
--   Point Height Weighted Fiber Sum
-- statement:
--   Definitions and structural lemmas for Point Height Weighted Fiber Sum, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PointHeightWeightedFiberSum.lean

import Mathlib
import Definitions.hex_e6.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinsumLifts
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
open CategoryTheory AlgebraicGeometry TopologicalSpace NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Formalism.BasicNotions GlobalTheory GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.ArInt GlobalTheory.Mean4 GlobalTheory.Mean4O
namespace GlobalTheory.Mean4O.WeightHt
variable {F : Type} [Field F] [NumberField F] {Y : Var F} (V : Cover Y)
end GlobalTheory.Mean4O.WeightHt


