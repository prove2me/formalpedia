-- Prove2me | Definitions.hex_e2.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GlobalAtOfLocalRoots
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_GlobalAtOfLocalRoots
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T18:05:51.974258+00:00
-- url     : https://prove2.me/theorems/e202dd87-ba95-5f91-9419-860e1d4e066c
-- title:
--   Global At Of Local Roots
-- statement:
--   Definitions and structural lemmas for Global At Of Local Roots, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GlobalAtOfLocalRoots.lean

import Mathlib
import Definitions.hex_cd.hex_fa.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GlobalHeightBoundIffAtGoodPrimes
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_98.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsHomogeneousAevalOfWeighted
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
open CategoryTheory Limits AlgebraicGeometry IsLocalRing MvPolynomial
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.DV Formalism.DegreeFormula Formalism.MainNotions.LatticeTransfer Formalism.MainNotions.WeightThresholdDefs
open GlobalTheory GlobalTheory.QCoh GlobalTheory.CechPic GlobalTheory.Vert GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.Mean4O GlobalTheory.MixedLocalChains
open Finset GlobalTheory.HodgeTateGlobal
namespace GlobalTheory.MixedGlobalChern
section Model
variable {D : D7} {p : ℕ} [Fact p.Prime] {N j : ℕ} {jc : KW p →+* ℂ}
end Model
end GlobalTheory.MixedGlobalChern
namespace GlobalTheory.MixedGlobalChern
end GlobalTheory.MixedGlobalChern


