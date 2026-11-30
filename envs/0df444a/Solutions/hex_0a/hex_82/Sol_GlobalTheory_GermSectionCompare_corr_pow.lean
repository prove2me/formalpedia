-- Prove2me | solution 1 for GlobalTheory.GermSectionCompare.corr_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T10:54:13.70818+00:00
-- url     : https://prove2.me/submissions/b49d606e-b5aa-4546-8342-e8c9f87cc15c

import Mathlib
import Definitions.hex_18.hex_ed.Def_Development_AbelianVarietyTheory_BlockTheory_ExistenceTori_PrimitiveGermFrames
import Definitions.hex_46.hex_a3.Def_Formalism_LocalToGlobal_ProjectiveLattices_IsChartIff
import Definitions.hex_79.hex_e1.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_GermDJet
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_c6.hex_4e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_LBCorr
import Definitions.hex_9d.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_IsGermGIffExistsFrame
import Theorems.hex_c9.hex_ab.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_corr_of_val
import Theorems.hex_22.hex_ec.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_corr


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
open GlobalTheory GlobalTheory.GermSectionCompare
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open GlobalTheory.IndefiniteRowSideFullHecke.JetChartLaws GlobalTheory.IndefiniteRowSideFullHecke.RigidAdjointFrameLaws GlobalTheory.IndefiniteRowSideFullHecke.PrimitiveGermFrames Formalism.MainNotions.ModuliIntegralCharts.H1.GermD
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {X₀ : Scheme.{0}} (t : SAB H X₀)
namespace GlobalTheory.GermSectionCompare
theorem _root_.solution (hL : t.PP.L.IsLB) {T : Over X₀} {p : T ⟶ t.G} {K : Type} [Fintype K]
    {φ : K → (T.left ⟶ t.G.left)} {ε : K → ℤ}
    (u : LB.Gen (LB.LinComb t.PP.L (Y := T.left) (K := Fin 1) (fun _ => p.left) (fun _ => 1)))
    (g : LB.Gen (LB.LinComb t.PP.L φ ε)) (k : ℕ) (h : LB.Gen.Corr t.PP.L _ _ _ _ u g) :
    LB.Gen.Corr t.PP.L _ _ _ _ (Out.powFrame t.G t.PP.L p u (k : ℤ)) (genPowG t φ ε g k) :=
  corr_of_val hL fun _ _ hJ => (map_zpow _ _ _).trans ((zpow_natCast _ _).trans
    ((congrArg (· ^ k) (val_corr hJ h (𝟙 _))).trans (map_pow _ _ _).symm))
end GlobalTheory.GermSectionCompare
