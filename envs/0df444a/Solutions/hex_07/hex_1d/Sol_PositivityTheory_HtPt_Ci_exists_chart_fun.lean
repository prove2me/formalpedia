-- Prove2me | solution 1 for PositivityTheory.HtPt.Ci.exists_chart_fun
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T12:39:26.760364+00:00
-- url     : https://prove2.me/submissions/3cd8c7bb-0717-41c3-b41a-8855acaa8e6e

import Mathlib
import Definitions.hex_ed.hex_d5.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_CurveSemiAbelianConjecture
import Definitions.hex_81.hex_15.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_SeparableFormGroupElementFixesUniquePositiveLine
import Definitions.hex_d7.hex_62.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_Proportional
import Definitions.hex_f5.hex_57.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsUnitIffUnitAt
import Definitions.hex_1f.hex_47.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsUniqueCentreLocalHomStatement
import Definitions.hex_f6.hex_e3.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ValuativeLiftExistsUniqueStatement
import Definitions.hex_9e.hex_b3.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RegAtIffChartLocalizationStatement
import Definitions.hex_eb.hex_a5.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_PrimeChartExistsUniquePointStatement
import Definitions.hex_75.hex_43.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_OfMem
import Definitions.hex_ef.hex_ea.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_CiCurveIn
import Theorems.hex_cd.hex_68.Thm_GlobalTheory_CompanionTheory_Ar_ChartPrimes_isUnit_iff_unitAt
import Theorems.hex_7b.hex_95.Thm_GlobalTheory_CompanionTheory_Ar_ValHom_isUnit_iff_unitAt


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open AlgebraicGeometry CategoryTheory NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Crv GlobalTheory.CompanionTheory.Ar.Conj
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Ci
variable {X : Scheme.{0}} {Ω : Type} [Field Ω] {ξ : Spec (CommRingCat.of Ω) ⟶ X}
namespace PositivityTheory.HtPt.Ci
theorem _root_.solution {κ : Type} {x : κ → Ω} (tie : CoordTie ℤ ξ x) {c : κ} {p : Cpt ξ} (hp : InChart ξ x c p)
    {U : X.Opens} (hU : p.1 ∈ U) : ∃ a ∈ Algebra.adjoin ℤ (Set.range fun j => x j / x c), unitAt ξ p a ∧
      ∀ q : Cpt ξ, InChart ξ x c q → unitAt ξ q a → q.1 ∈ U := by
  obtain ⟨W, hW, hm⟩ := tie.affine c hp.1
  have hmem : ∀ q : Cpt ξ, InChart ξ x c q → q.1 ∈ W := fun q hq => (hm q.1).2 ⟨q.2, hq⟩
  obtain ⟨f, hf1, hf2⟩ := hW.exists_basicOpen_le (V := U) ⟨p.1, hU⟩ (hmem p hp)
  have hg : genPt ξ ∈ W := p.2.mem_open W.2 (hmem p hp)
  have key : ∀ (q : Cpt ξ) (hq : q.1 ∈ W), genMap ξ q (X.presheaf.germ W q.1 hq f) =
      (Scheme.stalkClosedPointTo ξ).hom (X.presheaf.germ W (genPt ξ) hg f) := fun q hq =>
    congrArg (Scheme.stalkClosedPointTo ξ).hom (X.presheaf.germ_stalkSpecializes_apply hq q.2 f)
  refine ⟨_, (tie.ring c hp.1 _).2 fun q hq => ⟨_, key q (hmem q hq)⟩, ?_, fun q hq hu => hf1 ?_⟩
  · rw [← key p (hmem p hp), ← ValHom.isUnit_iff_unitAt ξ tie.gen]
    exact (X.mem_basicOpen f p.1 (hmem p hp)).1 hf2
  · rw [← key q (hmem q hq), ← ValHom.isUnit_iff_unitAt ξ tie.gen] at hu
    exact (X.mem_basicOpen f q.1 (hmem q hq)).2 hu
end PositivityTheory.HtPt.Ci
