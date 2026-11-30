-- Prove2me | Definitions.hex_d5.hex_b4.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_InjROfVanKG
-- name    : CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_InjROfVanKG
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-30T15:52:28.851748+00:00
-- url     : https://prove2.me/theorems/d5b4466a-8b86-5ef3-b79e-a230432bc742
-- title:
--   Inj ROf Van KG
-- statement:
--   Definitions and structural lemmas for Inj ROf Van KG, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/InjROfVanKG.lean

import Mathlib
import Definitions.hex_cc.hex_c2.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_FarRegularity_LKTExists
import Definitions.hex_17.hex_e2.Def_CompanionTheory_HarishChandraModules_LowKTypeMultiplicity_EigenspaceCyclicDensity_CreationOperators_FilterAll
import Definitions.hex_de.hex_c8.Def_CompanionTheory_HarishChandraModules_LowKTypeMultiplicity_EigenspaceCyclicDensity_CreationOperators_KoszulDifferentialAnticommutator
import Definitions.hex_98.hex_2b.Def_CompanionTheory_HarishChandraModules_LowKTypeMultiplicity_EigenspaceCyclicDensity_CreationOperators_WtProj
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
namespace GlobalTheory.CompanionTheory.RgExhInjR
open CompanionTheory.D.LK CompanionTheory.D.LK.Car CompanionTheory.RgExh.U
open Formalism.REAL (GlRel KHighest IsWeight)
open CompanionTheory.D.DSIC (KRel KUnit)
open PI.UpqRep (rhoC)
variable {n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
end GlobalTheory.CompanionTheory.RgExhInjR


