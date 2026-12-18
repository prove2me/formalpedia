-- Prove2me | Definitions.hex_24.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CkChainPeriodicRelation
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_CkChainPeriodicRelation
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-18T03:34:13.672652+00:00
-- url     : https://prove2.me/theorems/24f5e846-6735-549b-abdb-6f88f15e4b9a
-- title:
--   Ck Chain Periodic Relation
-- statement:
--   Definitions and structural lemmas for Ck Chain Periodic Relation, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CkChainPeriodicRelation.lean

import Mathlib
import Definitions.hex_cd.hex_fa.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GlobalHeightBoundIffAtGoodPrimes
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_a2.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CkAdditiveCompositionStatement
import Definitions.hex_fd.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CkAdditiveExtensionStatement
import Definitions.hex_65.hex_29.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CkRootMultiplicationScalingStatement
import Definitions.hex_48.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CkFrobeniusScalingStatement
import Definitions.hex_f8.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CkPresentationInvariantStatement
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
set_option synthInstance.maxHeartbeats 400000
noncomputable section
namespace GlobalTheory.ChainPeriod
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {p : ℕ} [Fact p.Prime] [CharZero O]
  {B : Vert.Model O}
end GlobalTheory.ChainPeriod


