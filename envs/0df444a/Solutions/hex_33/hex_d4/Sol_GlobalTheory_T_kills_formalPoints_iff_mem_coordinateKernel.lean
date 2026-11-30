-- Prove2me | solution 1 for GlobalTheory.T.kills_formalPoints_iff_mem_coordinateKernel
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T07:46:31.136826+00:00
-- url     : https://prove2.me/submissions/47003256-ef57-4d49-8e89-270a1c1b900b

import Mathlib
import Definitions.hex_9d.hex_39.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_KillsFormalPointsIffMemCoordinateKernel
import Definitions.hex_4f.hex_58.Def_Development_AbelianVarietyTheory_Definitions_PlaceAdaptation_AdaptStd
import Definitions.hex_5d.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_KillsFormalPointsIffMemCoordinateKernelStatement
import Theorems.hex_62.hex_b2.Thm_GlobalTheory_PlaceInt_FormKer_kills_iff_mem_kerM


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ GlobalTheory.PtTie
open ReciprocityTheory.ChartRestriction.G.TB (dAct dLin)
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.PlaceInt
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (Dw : Datum H) (l : Level H) (Xo : Moduli Dw l) (c : Coeff l) [StarRing (𝓞 E)], (∀ a : 𝓞 E, star a = H.bar a) → ∀ (T : CDVR) (io : c.F →+* T.Fr) (y : IntFr Xo c T io) (C : IntegralChartA3 Xo c T io y), ∀ B : FB T.V (chD C.ch) (𝓞 E), IsBT C B → ∀ (n : ℕ) (mu : Matrix (Fin n) (Fin n) (𝓞 E)) (a : Fin n → (ptO Xo (xOf y) ⟶ Xo.univ.t.G)) (α : Fin n → Fin (chD C.ch) → T.V), (∀ b, FormPt C (a b) (α b)) → (Kills Xo mu a ↔ α ∈ kerM B mu) := by
  first | exact @GlobalTheory.PlaceInt.FormKer.kills_iff_mem_kerM | exact GlobalTheory.PlaceInt.FormKer.kills_iff_mem_kerM | (intros; apply GlobalTheory.PlaceInt.FormKer.kills_iff_mem_kerM <;> assumption)
end _root_.GlobalTheory.T
