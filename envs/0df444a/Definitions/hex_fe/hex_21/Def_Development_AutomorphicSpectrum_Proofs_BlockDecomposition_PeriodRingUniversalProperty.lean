-- Prove2me | Definitions.hex_fe.hex_21.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PeriodRingUniversalProperty
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PeriodRingUniversalProperty
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-04T00:15:38.060623+00:00
-- url     : https://prove2.me/theorems/fe216052-242a-5a8b-9131-986f33aea444
-- title:
--   Period Ring Universal Property
-- statement:
--   Definitions and structural lemmas for Period Ring Universal Property, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PeriodRingUniversalProperty.lean

import Mathlib
import Definitions.hex_32.hex_99.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_MapUSharp
import Definitions.hex_30.hex_7f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_ValuationOfValuationModSquare
import Definitions.hex_c4.hex_c2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsAdicCompleteOfPowEqZero
import Definitions.hex_7f.hex_92.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PeriodRingBaseChangeFromUniversalStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry DividedPowers GroundTheory.PAdicHodge GlobalTheory.LogCris GlobalTheory.PDA CrystallineSemistableComparison CrystallineSemistableComparison.CH CrystallineSemistableComparison.PAlg CrystallineSemistableComparison.B
namespace GlobalTheory.CompanionTheory.AcrUniv
section Tens
variable {R S T C B : Type} [CommRing R] [CommRing S] [CommRing T] [CommRing C] [CommRing B]
  [Algebra R S] [Algebra R T] [Algebra R C] [Algebra S C] [Algebra T C]
  [IsScalarTower R S C] [IsScalarTower R T C]
end Tens
end GlobalTheory.CompanionTheory.AcrUniv
namespace GlobalTheory.CompanionTheory.AcrUniv
end GlobalTheory.CompanionTheory.AcrUniv


