-- Prove2me | Definitions.hex_6c.hex_df.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_GoodRowsPrincipalLevelAreRows
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_GoodRowsPrincipalLevelAreRows
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-07T21:02:10.237233+00:00
-- url     : https://prove2.me/theorems/6cdf922e-81d1-53c7-94fc-784c02f8fa55
-- title:
--   Good Rows Principal Level Are Rows
-- statement:
--   Definitions and structural lemmas for Good Rows Principal Level Are Rows, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/GoodRowsPrincipalLevelAreRows.lean

import Mathlib
import Definitions.hex_d8.hex_55.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_ParRowZero
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_69.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MeasColOfChoice
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.L2.DIV
open IsDedekindDomain NumberField MeasureTheory GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.Grow
open GlobalTheory.IndefiniteRowSideFullHecke.LevelPlusSubgroup (coefPlus Cols SizeRows)
open GlobalTheory.SepRows
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.SepRows.Good
section General
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {n : ℕ}
end General
variable {D : D7} {T : Type}
end GlobalTheory.SepRows.Good


