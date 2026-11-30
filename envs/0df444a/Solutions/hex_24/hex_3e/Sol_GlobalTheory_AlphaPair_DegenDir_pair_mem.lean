-- Prove2me | solution 1 for GlobalTheory.AlphaPair.DegenDir.pair_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T13:21:45.877555+00:00
-- url     : https://prove2.me/submissions/11ac283e-bcc9-413f-83c5-f0d796b44ac8

import Mathlib
import Definitions.hex_ca.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_CubWeilOfInjective
import Definitions.hex_01.hex_12.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_AddPCvOfAddMod
import Definitions.hex_34.hex_51.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_EvalPowerSeriesEqOneOfTwoAxesStatement
import Definitions.hex_64.hex_75.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_EvPFirstOrderOfEqOne
import Definitions.hex_e3.hex_28.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_NotNondegenerateOfDegenerateSeriesDirection

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ (PS ev pt addOf)
open ReciprocityTheory.PGsh.Be2 (nEval)
open GlobalTheory.UU (CubWeil)
attribute [local instance] Over.cartesianMonoidalCategory
open Formalism.L2.FormalSeriesBounds IsLocalRing GlobalTheory.AlphaPair
open scoped CategoryTheory.Obj
open GlobalTheory GlobalTheory.AlphaPair GlobalTheory.AlphaPair.DegenDir
variable {R A : Type} [CommRing R] [CommRing A] [Algebra R A] {d : ℕ}
namespace GlobalTheory.AlphaPair.DegenDir
theorem _root_.solution {I : Ideal A} {a b : Fin d → A} (ha : ∀ j, a j ∈ I) (hb : ∀ j, b j ∈ I) (q : Fin 2 × Fin d) :
    ![a, b] q.1 q.2 ∈ I := by
  obtain ⟨i, j⟩ := q
  fin_cases i
  exacts [ha j, hb j]
end GlobalTheory.AlphaPair.DegenDir
