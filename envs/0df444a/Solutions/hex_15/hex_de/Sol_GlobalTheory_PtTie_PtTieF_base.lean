-- Prove2me | solution 1 for GlobalTheory.PtTie.PtTieF.base
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T21:28:30.957058+00:00
-- url     : https://prove2.me/submissions/e5452af3-5869-418a-89d1-c920cbfaa40e

import Mathlib
import Definitions.hex_fc.hex_2e.Def_Development_AbelianVarietyTheory_Definitions_Jets_JetsOnCopiesCompatibleFrames
import Definitions.hex_c3.hex_d5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CocycleIdentityIso
import Definitions.hex_1b.hex_5e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_H1algStatement
import Definitions.hex_a2.hex_10.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_CombBound4Of
import Definitions.hex_3d.hex_d3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_IsMixedOver
import Definitions.hex_69.hex_17.Def_Development_AbelianVarietyTheory_Definitions_Jets_ExistsSecTieFOfTies
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.DVR.QForm Formalism.MainNotions.ModuliIntegralCharts.H1 Formalism.MainNotions.ModuliIntegralCharts.H1.ExpBijectiveUniformisation Formalism.MainNotions.ModuliIntegralCharts.H1.GSt
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ
open ReciprocityTheory.ChartRestriction.G.PullbackSections (endT IsNormEnd IsMixedOver)
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.PtTie
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l} {c : Coeff l} {T : CDVR} {io : c.F →+* T.Fr} {y : letI := io.toAlgebra; FrPt Xo c T.Fr}
  (I : IntData Xo c T io y) (P : PELUnif (maximalIdeal T.V) I.G)
  (F : Type) [Field F] [Algebra T.Fr F] (xF : Sp F ⟶ Xo.X)
variable {I P F xF}
namespace GlobalTheory.PtTie
namespace PtTieF
theorem _root_.solution {x : TFK (R := T.V) F ⟶ P.A.A} {b : ptO Xo xF ⟶ Xo.univ.t.G} (h : PtTieF I P F xF x b) :
    xF = spMap (algebraMap T.Fr F) ≫ (letI := io.toAlgebra; y.x) := by
  letI := io.toAlgebra
  obtain ⟨r, h1, h2, -⟩ := h
  have hw : I.m1.φ ≫ Xo.univ.t.G.hom = I.t'.G.hom ≫ y.x := I.m1.cart.1.w
  have hb : b.left ≫ Xo.univ.t.G.hom = xF := Over.w b
  rw [← hb, ← h2, Category.assoc, hw, ← Category.assoc, h1]
end PtTieF
end GlobalTheory.PtTie
