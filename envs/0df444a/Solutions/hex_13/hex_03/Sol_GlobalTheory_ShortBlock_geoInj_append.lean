-- Prove2me | solution 1 for GlobalTheory.ShortBlock.geoInj_append
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T07:38:00.434028+00:00
-- url     : https://prove2.me/submissions/030d82aa-7d77-4baf-ba8f-eda033d36551

import Mathlib
import Definitions.hex_68.hex_ac.Def_Development_AbelianVarietyTheory_BlockTheory_ExistenceTori_BlockPolyLevelMove
import Definitions.hex_05.hex_5e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ThExprUniqOfChartIndep2
import Definitions.hex_a0.hex_07.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_BlockHarmLevOfBlockHarm
import Definitions.hex_bd.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ShortThetaValueExistsUniqueNaturalOfLaws
import Definitions.hex_9b.hex_83.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ShortThetaSumEqOfWitnessesCommonAlgebra
import Definitions.hex_e9.hex_55.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsFramedPointBaseChangeAlgHom
import Definitions.hex_13.hex_08.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_InZhGeoInjStable
import Definitions.hex_22.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_AbelianSchemeLawsUnconditional
import Definitions.hex_4c.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ShortSeriesBlockProduct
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
open GlobalTheory GlobalTheory.ShortBlock
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1
open MvPolynomial GlobalTheory.IndefiniteRowSideFullHecke
attribute [local instance] Over.cartesianMonoidalCategory
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Geo.Tor.Level H}
  {Xo : Moduli Dw l} {c : Coeff l}
theorem solution {S : Type} [CommRing S] {x : Sp S ⟶ Xo.X} {n₁ n₂ : ℕ} {J J₁ J₂ : Type} (e : J ≃ J₁ × J₂)
    {z₁ : J₁ → Fin n₁ → (ptO Xo x ⟶ Xo.univ.t.G)} {z₂ : J₂ → Fin n₂ → (ptO Xo x ⟶ Xo.univ.t.G)}
    (h₁ : GeoInj Xo x z₁) (h₂ : GeoInj Xo x z₂) :
    GeoInj Xo x (fun i => Fin.append (z₁ (e i).1) (z₂ (e i).2)) := by
  unfold GeoInj at *
  intro k _ ψ g hg i i' hii
  have h1 := h₁ k ψ g hg
  have h2 := h₂ k ψ g hg
  apply e.injective
  apply Prod.ext
  · apply h1
    funext b
    have := congrFun hii (Fin.castAdd n₂ b)
    simpa [Fin.append_left] using this
  · apply h2
    funext b
    have := congrFun hii (Fin.natAdd n₁ b)
    simpa [Fin.append_right] using this
