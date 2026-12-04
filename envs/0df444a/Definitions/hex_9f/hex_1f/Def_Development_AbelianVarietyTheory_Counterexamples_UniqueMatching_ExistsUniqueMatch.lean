-- Prove2me | Definitions.hex_9f.hex_1f.Def_Development_AbelianVarietyTheory_Counterexamples_UniqueMatching_ExistsUniqueMatch
-- name    : Development_AbelianVarietyTheory_Counterexamples_UniqueMatching_ExistsUniqueMatch
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-03T21:01:02.742843+00:00
-- url     : https://prove2.me/theorems/9f1f979e-a0d6-51f6-91e2-485fd9c58536
-- title:
--   Exists Unique Match
-- statement:
--   Definitions and structural lemmas for Exists Unique Match, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Counterexamples/UniqueMatching/ExistsUniqueMatch.lean

import Mathlib
import Definitions.hex_eb.hex_a8.Def_Formalism_LocalToGlobal_ProjectiveLattices_ArcPtX
import Definitions.hex_1c.hex_d8.Def_Formalism_LocalToGlobal_ProjectiveLattices_LieRel
import Definitions.hex_7c.hex_2c.Def_Formalism_LocalToGlobal_ProjectiveLattices_ArcTheta
import Definitions.hex_82.hex_d3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_UniversalCharts_UnivChartLoc
import Definitions.hex_1f.hex_24.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_LawsProved
import Definitions.hex_13.hex_90.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ThetaArc
import Definitions.hex_3e.hex_65.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_FlatBCSec
import Definitions.hex_22.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_AbelianSchemeLawsUnconditional
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
namespace GlobalTheory.ArcTieProbe
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l} {c : Coeff l} {O : Type} [CommRing O] {β : O →+* c.F}
section Comparison₂
variable (Y : Model Xo c β) {S R : Scheme.{0}} {i : S ⟶ R} {χ : R ⟶ Y.X} {t : SAB H R} (m : SABMap t Y.t χ)
  {t' : SAB H S}
def Tied {x : S ⟶ Xo.X} (m1 : SABMap t' Xo.univ.t x) (m2 : SABMap t' t i) : Prop :=
  ∃ g : t'.G.left ⟶ Y.oF.t.G.left, g ≫ Y.m0.toSABMap.φ = m1.φ ∧ g ≫ Y.m.φ = m2.φ ≫ m.φ
end Comparison₂
variable (Y : Model Xo c β) {K₁ : Type} [Field K₁] [Algebra c.F K₁] {b : O →+* K₁}
  (a : ArcIn Dw l β K₁ b) (χ : Sp (PowerSeries K₁) ⟶ Y.X)
  (W : ArcWit Y a (Ideal.span {PowerSeries.X}) (PowerSeries.C (R := K₁)) PowerSeries.X χ)
  [Algebra c.F (ArcS Dw K₁)]
end GlobalTheory.ArcTieProbe


