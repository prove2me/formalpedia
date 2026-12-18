-- Prove2me | Definitions.hex_2e.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalFiniteOfChain
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalFiniteOfChain
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-18T03:47:15.117709+00:00
-- url     : https://prove2.me/theorems/2e484979-5baf-5d51-915b-ce5ba6b37613
-- title:
--   Local Finite Of Chain
-- statement:
--   Definitions and structural lemmas for Local Finite Of Chain, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalFiniteOfChain.lean

import Mathlib
import Definitions.hex_cd.hex_fa.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GlobalHeightBoundIffAtGoodPrimes
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_80.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CkUniqueCharacterizationStatement
import Definitions.hex_a2.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CkAdditiveCompositionStatement
import Definitions.hex_65.hex_29.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CkRootMultiplicationScalingStatement
import Definitions.hex_50.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CkChainPeriodicRelationStatement
import Definitions.hex_20.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CapDegreeFinitePullbackStatement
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
namespace GlobalTheory.MixedLocalChains.ChainFin
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
variable (p : ℕ) [Fact p.Prime] [CharZero O] [CharP (ResidueField O) p]
end GlobalTheory.MixedLocalChains.ChainFin
namespace GlobalTheory.MixedLocalChains.ChainFin
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
variable (p : ℕ) [Fact p.Prime] [CharZero O] [CharP (ResidueField O) p]
end GlobalTheory.MixedLocalChains.ChainFin
namespace GlobalTheory.MixedLocalChains.ChainFin
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
variable (p : ℕ) [Fact p.Prime] [CharZero O] [CharP (ResidueField O) p]
end GlobalTheory.MixedLocalChains.ChainFin
namespace GlobalTheory.MixedLocalChains.ChainFin
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
variable (p : ℕ) [Fact p.Prime] [CharZero O] [CharP (ResidueField O) p]
end GlobalTheory.MixedLocalChains.ChainFin
namespace GlobalTheory.MixedLocalChains.ChainFin
end GlobalTheory.MixedLocalChains.ChainFin
end


