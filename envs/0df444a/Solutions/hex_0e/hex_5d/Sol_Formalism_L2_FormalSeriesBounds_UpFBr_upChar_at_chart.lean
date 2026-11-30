-- Prove2me | solution 1 for Formalism.L2.FormalSeriesBounds.UpFBr.upChar_at_chart
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T12:03:12.831578+00:00
-- url     : https://prove2.me/submissions/53956e4d-10fc-47c1-a402-d42aeed41dce

import Definitions.hex_3d.hex_c8.Def_Formalism_LocalToGlobal_CharacterGerms_RowTieUpFBrS
import Definitions.hex_30.hex_38.Def_Formalism_LocalToGlobal_CharacterGerms_RowTieUpFBrRP
import Definitions.hex_4a.hex_28.Def_Formalism_LocalToGlobal_CharacterGerms_RowTieUpFBrEF
import Definitions.hex_d1.hex_a2.Def_Formalism_LocalToGlobal_CharacterGerms_RowTieUpFBrPlB
import Definitions.hex_05.hex_f4.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePEmbIntSt
import Definitions.hex_90.hex_f4.Def_Formalism_LocalToGlobal_CharacterGerms_CharacterHypothesisUnramified
import Theorems.hex_47.hex_89.Thm_Formalism_L2_FormalSeriesBounds_UpFBr_upChar_at_chartL
import Theorems.hex_2c.hex_f9.Thm_Formalism_L2_FormalSeriesBounds_UpFBr_upFLaw_at_chart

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
open scoped BigOperators
open Classical
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds
open Formalism.L2.FormalSeriesBounds.UpFBr
open Formalism.IncomingBounds CharacteristicFromRanks ValuationFitting
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ ReciprocityTheory.ChartRestriction.G.Pdiv.AvDefs
open ReciprocityTheory.ChartRestriction.G.Pdiv.ChartF IsLocalRing
attribute [local instance] Over.cartesianMonoidalCategory
open Formalism.L2.Pj NumberField
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
variable (Xo : Moduli Dw l) (c : Coeff l) [StarRing (𝓞 E)]
variable {Xo c}
namespace Formalism.L2.FormalSeriesBounds.UpFBr
theorem _root_.solution {T : CDVR} {io : c.F →+* T.Fr} {y : IntFr Xo c T io} {C3 : IntChart T io y}
    {C : Type} [Field C] [CharZero C] {V : VF C} {ie : T.Fr →+* C} (hUp : UpFSt V.l) (hPlace : Pl.PlaceCriterionOfIdempotent)
    (hGeoJ : GeoJ T.V C3.I.G.G (𝓞 E) (fun a => C3.I.G.act.act a) (chD C3.ch) C3.FT C3.actT)
    (hie : EmbOK T V ie) (hd : ¬ ((V.l : ℤ) ∣ Algebra.discr ℤ (Module.Free.chooseBasis ℤ (𝓞 E))))
    {k : ℕ} {Y : FBChart C V (𝓞 E) (chD C3.ch)} (hY : IsBC C3 ie k Y)
    {Orb : Type} {d : ℕ} [NeZero d] {lab : Lab E Orb d} (ha : LabArith V io ie lab) (hg : LabGeo C3 ie Y lab)
    (hr : lab.RankOK Dw) (o : Orb) (Hc : ∀ g, (Y.raw (pairOfLab ha hg o)).CartHyp V g) :
    UPCharSt Y (pairOfLab ha hg o) Hc :=
  upChar_at_chartL hPlace (upFLaw_at_chart hUp Y.l_odd hGeoJ hie hd) hie hd hY ha hg hr o Hc
end Formalism.L2.FormalSeriesBounds.UpFBr
