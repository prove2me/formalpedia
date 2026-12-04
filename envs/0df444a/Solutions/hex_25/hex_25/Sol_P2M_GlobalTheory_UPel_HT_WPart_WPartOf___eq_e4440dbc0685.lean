-- Prove2me | solution 1 for P2M_GlobalTheory_UPel_HT_WPart_WPartOf___eq_e4440dbc0685
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T06:00:27.57714+00:00
-- url     : https://prove2.me/submissions/7efd7dda-2fa5-4359-ba40-240b0cf86a18

import Mathlib
import Definitions.hex_c6.hex_3e.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsRankOneIdem
import Definitions.hex_bb.hex_51.Def_Development_AbelianVarietyTheory_Statements_EllipticCurveLevels_RangeOnLieUnitEOne
import Definitions.hex_9e.hex_dd.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TorsionTowersOfDivisibleGroup
import Definitions.hex_3f.hex_bc.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsCompletionAt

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
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped NumberField TensorProduct
open GlobalTheory GlobalTheory.UPel GlobalTheory.UPel.HT GlobalTheory.UPel.HT.WPart
open GlobalTheory.UPel.HT GlobalTheory.VDiv GlobalTheory.VDefo GlobalTheory.MoritaHT GlobalTheory.IwLevel GlobalTheory.DrinLev.HT IsLocalRing
variable {p : ℕ} [Fact p.Prime]
variable {D : Datum p} {Ow : Type} [CommRing Ow] [Algebra ℤ_[p] Ow] {b : Base D Ow} {i₀ : Fin D.a}
open GlobalTheory.UPel.HT.WPart.WPartOf
variable {πw : WProj D b i₀} {T : Type} [CommRing T] [Algebra Ow T] {A : Over (Sp T)} [GrpObj A]
  [IsCommMonObj A] {a : Out.RingAct A D.O} {H : VarpiDivModule p Ow T}
namespace GlobalTheory.UPel.HT.WPart.WPartOf
theorem _root_.solution (w : WPartOf πw A a H) (x : Ow) (c : ℤ_[p] ⊗[ℤ] D.O) (hc : πw.π c = Matrix.scalar (Fin D.m) x) :
    (H.ι x : H.G ⟶ H.G) = w.iH ≫ ((w.t.ringAct a).padicExtend c : w.G ⟶ w.G) ≫ w.rH :=
  w.corner.2.2.2.2.2 x c hc
end GlobalTheory.UPel.HT.WPart.WPartOf
