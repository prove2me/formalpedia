-- Prove2me | solution 1 for GlobalTheory.PolArcExist.j_s
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-11T18:34:56.726662+00:00
-- url     : https://prove2.me/submissions/4cea9721-5e18-4ba4-ae3d-e78d1fe0acae

import Mathlib
import Definitions.hex_d8.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIntOfIsIntegral
import Definitions.hex_91.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PowerSeriesArcAbelianLocusStatement
import Definitions.hex_f5.hex_16.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PullbackModelArcTorusStatement
import Definitions.hex_a9.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PullbackModelArcValuation
import Theorems.hex_69.hex_c1.Thm_GlobalTheory_VB_IsVB_pullback


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField IsLocalRing TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R Formalism.L2.Pj
open GlobalTheory.Toroidal GlobalTheory.Models GlobalTheory.LN GlobalTheory.ShFam GlobalTheory.LocM GlobalTheory.TorRef
noncomputable section
open GlobalTheory GlobalTheory.PolArcExist
namespace GlobalTheory.PolArcExist
theorem _root_.solution {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H} {l : Level H}
    {Xo : Moduli D l} {c : Coeff l} {O : Type} [CommRing O] {β : O →+* c.F} (Y : Model Xo c β) :
    Y.j ≫ Y.s = pullback.snd _ _ ≫ spMap β := by
  rw [Model.j, Category.assoc, pullback.condition, ← Category.assoc, Y.jQ_over]
end GlobalTheory.PolArcExist
