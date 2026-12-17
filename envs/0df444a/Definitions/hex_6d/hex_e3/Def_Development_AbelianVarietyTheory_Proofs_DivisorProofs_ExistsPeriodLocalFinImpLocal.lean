-- Prove2me | Definitions.hex_6d.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPeriodLocalFinImpLocal
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPeriodLocalFinImpLocal
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T18:16:41.44087+00:00
-- url     : https://prove2.me/theorems/6de388a8-66db-52bb-9f39-420ea1e441f2
-- title:
--   Exists Period Local Fin Imp Local
-- statement:
--   Definitions and structural lemmas for Exists Period Local Fin Imp Local, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsPeriodLocalFinImpLocal.lean

import Definitions.hex_cd.hex_fa.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GlobalHeightBoundIffAtGoodPrimes
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry IsLocalRing MvPolynomial
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.DV Formalism.DegreeFormula Formalism.MainNotions.LatticeTransfer Formalism.MainNotions.WeightThresholdDefs
open GlobalTheory GlobalTheory.QCoh GlobalTheory.CechPic GlobalTheory.Vert GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.Mean4O GlobalTheory.MixedLocalChains
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.MixedLocalChains.Period
open Finset
end GlobalTheory.MixedLocalChains.Period


