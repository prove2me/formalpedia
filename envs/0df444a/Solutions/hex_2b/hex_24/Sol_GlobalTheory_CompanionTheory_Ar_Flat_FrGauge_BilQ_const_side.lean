-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Flat.FrGauge.BilQ.const_side
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T10:51:38.676906+00:00
-- url     : https://prove2.me/submissions/1689b9c3-95f0-495f-92b0-c07d3ffda18a

import Mathlib
import Definitions.hex_42.hex_4d.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SqMap
import Definitions.hex_c8.hex_ad.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_WickVanishing_HStable
import Definitions.hex_28.hex_e2.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SubstitutionBilinearFormTransform
import Theorems.hex_c2.hex_cf.Thm_GlobalTheory_CompanionTheory_Ar_Flat_FrGauge_BilQ_eval_first_point_eq_rename
import Theorems.hex_8d.hex_dc.Thm_GlobalTheory_CompanionTheory_Ar_Flat_FrGauge_BilQ_eval_second_point_eq_rename

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Flat.FrGauge GlobalTheory.CompanionTheory.Ar.Flat.FrGauge.BilQ
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Crv GlobalTheory.CompanionTheory.Ar.Conj GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Fl Formalism.L2.Pj GlobalTheory.CompanionTheory.Ar.Flat.FrGauge
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ (PS Pt ev pt comp1)
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
variable {R : Type} [CommRing R] {d d' : ℕ}
local notation "eX" => ReciprocityTheory.ChartRestriction.G.TB.WickVanishing.eXv
local notation "eZ'" => ReciprocityTheory.ChartRestriction.G.TB.WickVanishing.eZ
namespace GlobalTheory.CompanionTheory.Ar.Flat.FrGauge.BilQ
theorem _root_.solution {Qs : Fin d' → PS R 1 d} (hQ : ∀ i, MvPowerSeries.constantCoeff (Qs i) = 0)
    (p : Fin 2 × Fin d') :
    MvPowerSeries.constantCoeff (ev (n := 2) ![pt R d p.1] (Qs p.2)) = 0 := by
  obtain ⟨j, i⟩ := p
  fin_cases j
  · show MvPowerSeries.constantCoeff (ev (n := 2) ![pt R d 0] (Qs i)) = 0
    rw [eval_first_point_eq_rename, MvPowerSeries.constantCoeff_rename, hQ]
  · show MvPowerSeries.constantCoeff (ev (n := 2) ![pt R d 1] (Qs i)) = 0
    rw [eval_second_point_eq_rename, MvPowerSeries.constantCoeff_rename, hQ]
end GlobalTheory.CompanionTheory.Ar.Flat.FrGauge.BilQ
