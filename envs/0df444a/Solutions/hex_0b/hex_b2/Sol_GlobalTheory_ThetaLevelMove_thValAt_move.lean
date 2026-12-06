-- Prove2me | solution 1 for GlobalTheory.ThetaLevelMove.thValAt_move
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T23:16:25.587619+00:00
-- url     : https://prove2.me/submissions/dfb125bd-bf36-476d-b551-b333f1ba0649

import Mathlib
import Definitions.hex_bd.hex_b7.Def_Development_AbelianVarietyTheory_Definitions_Jets_EmbShortThLeThetaPlain
import Definitions.hex_dd.hex_aa.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_ThetaLeMsupOfSetC
import Definitions.hex_a6.hex_03.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_WeightedPrimeSumBound
import Definitions.hex_e4.hex_1f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_LatOfLamSt
import Definitions.hex_05.hex_5e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ThExprUniqOfChartIndep2
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_b2.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ShortThetaValueUnderLevelMove
import Definitions.hex_6b.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_AllUniformizationLawsHold
import Definitions.hex_52.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ActLevFullLevelGroupFramedPointsStatement
import Definitions.hex_8f.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_LevelActionMemThetaSeries
import Theorems.hex_d0.hex_be.Thm_GlobalTheory_FramedBaseChange_exists_frMap
import Theorems.hex_8f.hex_e0.Thm_GlobalTheory_ShortValMove_exists_move_baseChange
import Theorems.hex_41.hex_43.Thm_GlobalTheory_ShortValMove_exists_ptEquiv
import Theorems.hex_66.hex_7b.Thm_GlobalTheory_ThetaLevelMove_isVtOver_move
import Theorems.hex_51.hex_b5.Thm_GlobalTheory_ThetaLevelMove_nab_move
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option autoImplicit false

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
open GlobalTheory GlobalTheory.ThetaLevelMove
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1
open GlobalTheory.TranslMove GlobalTheory.VVRank GlobalTheory.ShortValMove
attribute [local instance] Over.cartesianMonoidalCategory
theorem solution (hLaw : Laws) (hCI : ChartIndepSt2) {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}
    {Dw : Datum H} {l : Geo.Tor.Level H} {Xo : Moduli Dw l} {c : Coeff l} [StarRing (𝓞 E)] {nab : NabV Xo c}
    (hnab : IsNab Xo c nab) {S : Type} [CommRing S] [Algebra c.F S] {ρ : Xo.X ⟶ Xo.X}
    {ν : SABMap Xo.univ.t Xo.univ.t ρ} {gM gA : Dw.La →ₗ[𝓞 E] Dw.La} {y y' : FrPt Xo c S}
    (hlev : IsLevMove ρ ν gM gA) (hmv : FrMove ρ ν y y') {n : ℕ} {a : (E →+* ℂ) × ℕ → ℕ}
    {P : MvPolynomial (LtN Dw n) c.F}
    (hP : P ∈ HHa Dw.mult n c.F ComplexEmbedding.conjugate (InPsi H) (fun τ i => a (τ, i)))
    {x : Fin n → Dw.La} {v : S} (hv : ThValAt Xo c nab y' x P v) :
    ThValAt Xo c nab y (fun b => gM (x b)) P v := by
  obtain ⟨S', _, _, φ, y₁', F', hff, hfr, hV, hval⟩ := hv
  obtain ⟨y₁, hy₁⟩ := GlobalTheory.FramedBaseChange.exists_frMap hLaw E H Dw l Xo c S S' φ y
  obtain ⟨hx, hu, pm, ω, hf, hs, hω, hR⟩ := exists_move_baseChange hmv hy₁ hfr
  obtain ⟨e, he⟩ := exists_ptEquiv ν hx
  have he' : ∀ p, p.left = (e.symm p).left ≫ ν.φ := fun p => by rw [← he, e.apply_symm_apply]
  have hact : ∀ p b, e (p ≫ Xo.univ.t.act.act b) = e p ≫ Xo.univ.t.act.act b := fun p b =>
    Over.OverMorphism.ext (by
      rw [he, Over.comp_left, Over.comp_left, he, Category.assoc, Category.assoc, ν.act])
  have hact' : ∀ p b, e.symm p ≫ Xo.univ.t.act.act b = e.symm (p ≫ Xo.univ.t.act.act b) := fun p b =>
    e.injective (by rw [hact, e.apply_symm_apply, e.apply_symm_apply])
  have hlv : ∀ q : Dw.La, e (levPt Xo y₁.x (gM q)) = levPt Xo y₁'.x q := fun q => by
    refine Over.OverMorphism.ext ?_
    rw [he, levPt, levPt, Over.comp_left, Over.comp_left, Category.assoc, hlev.2.1, Over.toUnit_left,
      Over.toUnit_left]
    exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) hx.symm)
  choose F hF hFF using fun b : Fin n =>
    isVtOver_move hLaw hf hs hω hR l.M (ok := KilledBy Xo (l.Mb ^ 2)) (t := levPt Xo y₁.x (gM (x b)))
      (fun p hp op => ⟨e.symm p, he' p, by rw [← map_pow, hp, ← hlv, e.symm_apply_apply],
        fun r hr => by rw [hact', op r hr, map_one]⟩) (hV b)
  refine ⟨S', inferInstance, inferInstance, φ, y₁, F, hff, hy₁, hF, ?_⟩
  rw [hval, thExpr, thExpr, nab_move hLaw hCI hnab hx hf hs hω hu hP l.M F F' hFF]
