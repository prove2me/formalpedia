-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.FiltrationCocycleLiftCriterion.splits_of_modEq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T01:12:54.495701+00:00
-- url     : https://prove2.me/submissions/99d2dd5e-5e39-4e9a-a8b3-ea07395d2c91

import Definitions.hex_ad.hex_83.Def_Formalism_LocalToGlobal_GlobalTheory_GL2_Statement
import Definitions.hex_86.hex_b0.Def_Formalism_SharpRestriction_GlobalSchurBounds_TopDensityNGeSixteen
import Definitions.hex_4e.hex_b6.Def_Formalism_LocalRingCardinality_SpanPowerMembership_ExampleLayerExistsGenerators
import Definitions.hex_a8.hex_35.Def_Formalism_FrobeniusOrbits_FrobeniusOrbitsProofs_EqZeroOfNegEq
import Definitions.hex_1f.hex_8b.Def_Formalism_LocalToGlobal_GlobalTheory_GL2_ModEqOfNormOneMod
import Theorems.hex_68.hex_be.Thm_Formalism_L2_GlobalTheoryTheory_FiltrationCocycleLiftCriterion_NE_pos

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.FiltrationCocycleLiftCriterion
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory Formalism.MainNotions.ShortIntervalPrimes NumberField
namespace Formalism.L2.GlobalTheoryTheory.FiltrationCocycleLiftCriterion
theorem _root_.solution (D : D7) (hC : CycSplit) {p : ℕ} (hp : p.Prime) (h1 : p ≡ 1 [MOD NE D]) :
    SplitsCompletely D p := by
  letI : Algebra D.host.E (CyclotomicField (NE D) ℚ) := D.host.cycEmb.toRingHom.toAlgebra
  exact hC (NE D) p D.host.E (NE_pos D) hp h1
end Formalism.L2.GlobalTheoryTheory.FiltrationCocycleLiftCriterion
