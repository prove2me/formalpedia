-- Prove2me | Definitions.hex_b1.hex_5b.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_FarRegOfLktUnitIneqFarNum
-- name    : CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_FarRegOfLktUnitIneqFarNum
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-30T15:52:57.093352+00:00
-- url     : https://prove2.me/theorems/b15bbb3c-6952-59cd-b950-0be7df12e631
-- title:
--   Far Reg Of Lkt Unit Ineq Far Num
-- statement:
--   Definitions and structural lemmas for Far Reg Of Lkt Unit Ineq Far Num, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/FarRegOfLktUnitIneqFarNum.lean

import Mathlib
import Definitions.hex_cc.hex_c2.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_FarRegularity_LKTExists
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
namespace GlobalTheory.CompanionTheory.FarRegularityLevels
open CompanionTheory.RgExh CompanionTheory.RgExh.U
open Formalism.REAL (GlRel IsUnitary KHighest IsWeight)
open PI.UpqRep (rhoC rhoN lowK nsq vNormSq)
variable {n : ℕ}
open Classical in

def levS (y : ℕ → ℝ) (L : ℝ) (m : ℕ) : ℕ := ((range m).filter fun i => L ≤ y i - y (i + 1)).card
end GlobalTheory.CompanionTheory.FarRegularityLevels


