-- Prove2me | Definitions.hex_45.hex_6a.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_VanKGOf
-- name    : CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_VanKGOf
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-30T15:52:41.080456+00:00
-- url     : https://prove2.me/theorems/456ae7a6-979d-5c22-a6e3-16c216f00d3c
-- title:
--   Van KGOf
-- statement:
--   Definitions and structural lemmas for Van KGOf, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/VanKGOf.lean

import Definitions.hex_cc.hex_c2.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_FarRegularity_LKTExists
import Definitions.hex_20.hex_1f.Def_CompanionTheory_HarishChandraModules_LowKTypeMultiplicity_EigenspaceCyclicDensity_LowKTypeMultiplicityOneUnconditional
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset
noncomputable section
namespace GlobalTheory.CompanionTheory.RgExhVanKG
open CompanionTheory.D.LK
open CompanionTheory.D.LK.Car
open CompanionTheory.RgExh.U
open Formalism.REAL (GlRel KHighest IsWeight CasK)
open PI.UpqRep (rhoC nsq)
open CompanionTheory.D.DSIC (KRel KUnit KStab)
end GlobalTheory.CompanionTheory.RgExhVanKG


