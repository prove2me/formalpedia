-- Prove2me | solution 1 for GlobalTheory.TransUnit.lim_mem
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T10:18:53.201616+00:00
-- url     : https://prove2.me/submissions/f54b38b8-d0a2-4929-8cb8-71d8fef5f1ab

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
import Theorems.hex_d7.hex_0b.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_GermD_homAt_comp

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
theorem solution (W : t.G.left.Opens) (hW : ⊤ ≤ η[t.G].left ⁻¹ᵁ W) : ⊤ ≤ X.left ⁻¹ᵁ W := by
  let χ : PS V 1 d →ₐ[V] V := (jetAug : Jet V _ 0 →ₐ[V] V).comp (jetA _ 0)
  have hs : Function.Surjective (χ : PS V 1 d →+* V) := fun a => ⟨algebraMap V _ a, χ.commutes a⟩
  have e : Formalism.L2.Pj.homAt (𝟙 (Sp V)) χ ≫ X = 1 := by
    rw [← GermD.homAt_comp, Category.assoc, hX 0, hc.zero 0]
  have e' : spMap (χ : PS V 1 d →+* V) ≫ X.left = (toUnit (overAt (𝟙 (Sp V)) V)).left ≫ η[t.G].left :=
    congrArg (fun q => q.left) e
  have : IsLocalHom (CommRingCat.ofHom (χ : PS V 1 d →+* V)).hom := IsLocalHom.of_surjective _ hs
  have h : ((toUnit (overAt (𝟙 (Sp V)) V)).left ≫ η[t.G].left) (closedPoint V) ∈ W := hW trivial
  rw [← e'] at h
  have h2 : spMap (χ : PS V 1 d →+* V) (closedPoint V) = closedPoint (PS V 1 d) := Spec_closedPoint
  have h3 : closedPoint (PS V 1 d) ∈ (X.left ⁻¹ᵁ W : (Sp (PS V 1 d)).Opens) := by rw [← h2]; exact h
  exact ((IsLocalRing.closedPoint_mem_iff _).1 h3).ge
