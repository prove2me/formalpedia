-- Prove2me | Definitions.hex_35.hex_7c.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_HighestWeightVectorKilledByRaisingStatement
-- name    : CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_HighestWeightVectorKilledByRaisingStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-30T15:54:01.540161+00:00
-- url     : https://prove2.me/theorems/357cb7be-45c8-5376-ad18-41473bdf81bb
-- title:
--   Highest Weight Vector Killed By Raising Statement
-- statement:
--   Definitions and structural lemmas for Highest Weight Vector Killed By Raising Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/HighestWeightVectorKilledByRaisingStatement.lean

import Mathlib
import Definitions.hex_2f.hex_d1.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_HighestWeightVectorKilledByRaising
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


