-- Prove2me | solution 1 for GlobalTheory.TransUnit.unit_ext_jets
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T08:50:06.100987+00:00
-- url     : https://prove2.me/submissions/f9a7a51a-1319-4960-984c-267dd2ce1666

import Mathlib
import Definitions.hex_bc.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_SmallPointsSubstitutionAlgHomSinglePoint
import Definitions.hex_a1.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_FormalGroupPointsOfIntegralChartSpec
import Definitions.hex_83.hex_90.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_IntegralChartFormalBiextensionGaugeBound
import Definitions.hex_4e.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_SurjectiveAppTopIntegralModelSquare
import Definitions.hex_fd.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_JetFramesDifferByUnitEachOrder
import Definitions.hex_70.hex_52.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExistsPowerSeriesLimitOfCompatibleJetPointsStatement
import Definitions.hex_8c.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_SpecPowerSeriesHomExtOfJetsStatement
import Definitions.hex_2d.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ConstantSectionEqLimitChartPointStatement
import Definitions.hex_92.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExistsSymmetricLiftOddOrderLocalRingStatement
import Definitions.hex_b5.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_SymmetricLiftOrderSymmetryMultiplicativityStatement
import Definitions.hex_56.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_GermSymmetricTranslateFibreEqModelStatement
import Definitions.hex_df.hex_34.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_EvalThetaSeriesMulQuadraticPartialsStatement
import Definitions.hex_d6.hex_04.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_EvalIotaSeriesEqQuadraticInversionPartialsStatement
import Definitions.hex_ac.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExistsTranslateUnitSymmetricFormalGroupPoint
import Theorems.hex_1f.hex_3a.Thm_GlobalTheory_LinkRel_VV_ext_pref
import Theorems.hex_44.hex_da.Thm_GlobalTheory_TransUnit_VV_eq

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
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ GlobalTheory.PtTie
open ReciprocityTheory.ChartRestriction.G.TB (dAct dLin)
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.PlaceInt
open GlobalTheory.PlaceInt.FormalPts GlobalTheory.LinkRel GlobalTheory.FrameBiextId
open GlobalTheory GlobalTheory.TransUnit
variable {V : Type} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V] [IsAdicComplete (maximalIdeal V) V] [CharZero V]
  {d : ℕ} {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} [StarRing (𝓞 E)] {B : FB V d (𝓞 E)}
  {k n : ℕ}
variable {t : SAB H (Sp V)} {x : ∀ m, jOG (𝟙 (Sp V)) d m 1 ⟶ t.G} {X : limO V d 1 ⟶ t.G} (hX : IsLimit x X)
variable {κ : Type} [Fintype κ] {tg : κ → (Sp (DualNumber V) ⟶ t.G.left)} {uvec : κ → Fin d → V}
  (hc : IsChartG t (𝟙 (Sp V)) d B.G.F B.A.act tg uvec x)
include hX hc
variable {j : t.PP.L.ι} (hj : ⊤ ≤ η[t.G].left ⁻¹ᵁ t.PP.L.U j)
include hj
variable {e : ∀ m, FrTyG t (𝟙 (Sp V)) d x m} {ε₀ : PS V 2 d} (hε : PowGerm.IsEps t x e j ε₀)
include hε
omit hX hc hj hε
theorem solution (j : t.PP.L.ι) {f g : (PS V n d)ˣ}
    (h : ∀ m (y : (jOG (𝟙 (Sp V)) d m n).left) J, Pref t.PP.L j y J →
      gu (A := Jet V (Fin n × Fin d) m) y (Units.map (jetA (V := V) (Fin n × Fin d) m : PS V n d →* _) f) =
      gu (A := Jet V (Fin n × Fin d) m) y (Units.map (jetA (V := V) (Fin n × Fin d) m : PS V n d →* _) g)) : f = g := by
  exact Units.ext (VV_ext_pref j fun m y J hJ =>
    (VV_eq m y _).trans ((congrArg Units.val (h m y J hJ)).trans (VV_eq m y _).symm))
