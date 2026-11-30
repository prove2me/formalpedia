-- Prove2me | Definitions.hex_66.hex_0c.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_FiniteDimInvariantSubspaceAdjointPairStatement
-- name    : CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_FiniteDimInvariantSubspaceAdjointPairStatement
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-30T16:00:58.172188+00:00
-- url     : https://prove2.me/theorems/660c066e-c7dc-4c62-ad49-61b6a095845f
-- title:
--   Finite Dim Invariant Subspace Adjoint Pair Statement
-- statement:
--   Definitions and structural lemmas for Finite Dim Invariant Subspace Adjoint Pair Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/FiniteDimInvariantSubspaceAdjointPairStatement.lean

import Mathlib
import Definitions.hex_d2.hex_c4.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_FiniteDimInvariantSubspaceAdjointPair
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


