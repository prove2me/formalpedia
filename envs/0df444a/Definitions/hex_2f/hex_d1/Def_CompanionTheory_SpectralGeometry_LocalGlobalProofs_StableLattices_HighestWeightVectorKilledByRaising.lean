-- Prove2me | Definitions.hex_2f.hex_d1.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_HighestWeightVectorKilledByRaising
-- name    : CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_HighestWeightVectorKilledByRaising
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-30T15:52:36.853427+00:00
-- url     : https://prove2.me/theorems/2fd14af0-df6e-5f96-9395-8d3ee02e6783
-- title:
--   Highest Weight Vector Killed By Raising
-- statement:
--   Definitions and structural lemmas for Highest Weight Vector Killed By Raising, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/HighestWeightVectorKilledByRaising.lean

import Mathlib
import Definitions.hex_cc.hex_c2.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_FarRegularity_LKTExists
import Definitions.hex_1a.hex_f8.Def_CompanionTheory_HarishChandraModules_LowKTypeMultiplicity_EigenspaceCyclicDensity_CreationOperators_DifferentialBoundedSupport
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset CompanionTheory.RgExh CompanionTheory.RgExh.U
open CompanionTheory.D.LK (Pos Cn ann cre lift bd om cpt allT LocFin)
open Formalism.REAL (GlRel KHighest IsWeight)
open CompanionTheory.D.DSIC (KUnit)
open scoped InnerProductSpace
noncomputable section
namespace GlobalTheory.CompanionTheory.RgExh
end GlobalTheory.CompanionTheory.RgExh


