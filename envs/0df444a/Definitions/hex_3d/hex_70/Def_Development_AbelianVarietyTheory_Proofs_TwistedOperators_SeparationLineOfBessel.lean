-- Prove2me | Definitions.hex_3d.hex_70.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SeparationLineOfBessel
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_SeparationLineOfBessel
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-07T21:00:50.509478+00:00
-- url     : https://prove2.me/theorems/3d70b56b-5fd6-54e9-bed6-5f8e8f8ca26e
-- title:
--   Separation Line Of Bessel
-- statement:
--   Definitions and structural lemmas for Separation Line Of Bessel, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/SeparationLineOfBessel.lean

import Mathlib
import Definitions.hex_d8.hex_55.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_ParRowZero
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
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
namespace GlobalTheory.SepRows
attribute [local instance] Formalism.BasicNotions.Host.cmStar
end GlobalTheory.SepRows
end


