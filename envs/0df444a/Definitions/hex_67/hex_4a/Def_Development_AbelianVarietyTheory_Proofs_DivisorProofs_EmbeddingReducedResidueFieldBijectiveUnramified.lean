-- Prove2me | Definitions.hex_67.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EmbeddingReducedResidueFieldBijectiveUnramified
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_EmbeddingReducedResidueFieldBijectiveUnramified
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-29T11:41:57.601168+00:00
-- url     : https://prove2.me/theorems/674a0d83-6d81-583b-9a56-b173c8bca60a
-- title:
--   Embedding Reduced Residue Field Bijective Unramified
-- statement:
--   Definitions and structural lemmas for Embedding Reduced Residue Field Bijective Unramified, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EmbeddingReducedResidueFieldBijectiveUnramified.lean

import Mathlib
import Definitions.hex_1c.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ResidueEqZeroIffV
import Definitions.hex_2e.hex_e3.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_FrTanDirAlg
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MvPowerSeries IsLocalRing ReciprocityTheory.PGsh ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.FGDepth GlobalTheory.CharDepth GlobalTheory.FactorDepth GlobalTheory.IndefiniteRowSideFullHecke.TypedPartSplitPrimes GlobalTheory.PrimePart
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.PrimePart
open Formalism.MainNotions.ModuliIntegralCharts.H1.FrTanDirAlg
end GlobalTheory.PrimePart


