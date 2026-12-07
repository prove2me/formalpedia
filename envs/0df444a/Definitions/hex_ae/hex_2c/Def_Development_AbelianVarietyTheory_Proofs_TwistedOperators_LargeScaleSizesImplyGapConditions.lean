-- Prove2me | Definitions.hex_ae.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LargeScaleSizesImplyGapConditions
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_LargeScaleSizesImplyGapConditions
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-07T21:03:44.90155+00:00
-- url     : https://prove2.me/theorems/ae2cd026-a710-51f9-a1c1-605dd0e13797
-- title:
--   Large Scale Sizes Imply Gap Conditions
-- statement:
--   Definitions and structural lemmas for Large Scale Sizes Imply Gap Conditions, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/LargeScaleSizesImplyGapConditions.lean

import Mathlib
import Definitions.hex_d8.hex_55.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_ParRowZero
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_9e.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SizesOfSizeRows
import Theorems.hex_83.hex_0b.Thm_GlobalTheory_RowSizes_sizes_of_sizeRows

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.L2.DIV
open IsDedekindDomain NumberField MeasureTheory GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.Grow
open GlobalTheory.IndefiniteRowSideFullHecke.LevelPlusSubgroup (coefPlus Cols SizeRows)
open GlobalTheory.SepRows
namespace GlobalTheory.SepRows
attribute [local instance] Formalism.BasicNotions.Host.cmStar
theorem sizeGap_of_sizes : SizeGap :=
  fun _ => ⟨0, fun _ large₂ _ _ h => GlobalTheory.RowSizes.sizes_of_sizeRows large₂ h⟩
example : SizeGap := sizeGap_of_sizes
end GlobalTheory.SepRows
end


