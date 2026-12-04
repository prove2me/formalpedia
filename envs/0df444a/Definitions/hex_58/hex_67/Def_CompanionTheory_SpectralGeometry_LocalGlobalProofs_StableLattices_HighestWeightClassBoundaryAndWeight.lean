-- Prove2me | Definitions.hex_58.hex_67.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_HighestWeightClassBoundaryAndWeight
-- name    : CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_HighestWeightClassBoundaryAndWeight
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-03T18:29:57.979248+00:00
-- url     : https://prove2.me/theorems/5867b8ba-d97f-5cae-b3a1-37902b447108
-- title:
--   Highest Weight Class Boundary And Weight
-- statement:
--   Definitions and structural lemmas for Highest Weight Class Boundary And Weight, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/HighestWeightClassBoundaryAndWeight.lean

import Mathlib
import Definitions.hex_53.hex_1a.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_Bdy
import Definitions.hex_1a.hex_f8.Def_CompanionTheory_HarishChandraModules_LowKTypeMultiplicity_EigenspaceCyclicDensity_CreationOperators_DifferentialBoundedSupport
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset Polynomial
open Formalism.REAL (GlRel KHighest IsWeight qdet Tm qminor)
open CompanionTheory.D.LK (Pos Cn ann cre lift bd cpt allT wt ev)
open CompanionTheory.RgExh CompanionTheory.RgExh.U
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.SmGL GlobalTheory.DiscSpec
open GlobalTheory.CompanionTheory.RgCOBlock
noncomputable section
namespace GlobalTheory.CompanionTheory.RgCOBlock.TopU
variable {n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
end GlobalTheory.CompanionTheory.RgCOBlock.TopU


