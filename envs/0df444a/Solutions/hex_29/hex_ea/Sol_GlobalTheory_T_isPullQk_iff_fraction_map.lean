-- Prove2me | solution 1 for GlobalTheory.T.isPullQk_iff_fraction_map
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T10:17:16.386434+00:00
-- url     : https://prove2.me/submissions/a21c8dce-c06d-4b42-afc0-22c907290294

import Mathlib
import Definitions.hex_b7.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_IsPullQkIffFractionMap
import Mathlib
import Definitions.hex_b4.hex_f3.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IsFramedPointChangedByLetters
import Definitions.hex_75.hex_43.Def_Development_AbelianVarietyTheory_BlockTheory_HeightDefect_ArcFramePointTruncation
import Definitions.hex_cd.hex_01.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_IsPullQkIffFractionMapStatement
import Theorems.hex_06.hex_e9.Thm_GlobalTheory_QkPullDirect_isPullQk_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField CartesianMonoidalCategory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.ArcQ
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (A A' : Type) [CommRing A] [IsDomain A] [CommRing A'] [IsDomain A'] (g : A →+* A') (D₀ : Out.DegPre A) (D₁ : Out.DegPre A') (pd : Out.IsPullDeg g D₀ D₁), D₀.TauBimult → ∀ (k : ℕ) (p : Out.QkPt D₀ (FractionRing A) k) (q : Out.QkPt D₁ (FractionRing A') k), GlobalTheory.ArcPull.IsPullQk pd p q ↔ ∃ hg : Function.Injective g, pd.xe q.y = p.y ∧ q.g.b.left ≫ GlobalTheory.IndefiniteRowSideFullHecke.SectionsThroughEpsilonPoints.prOf pd = spMap (GlobalTheory.IndefiniteRowSideFullHecke.SectionsThroughEpsilonPoints.fracMap g hg) ≫ p.g.b.left ∧ ∀ x, GlobalTheory.IndefiniteRowSideFullHecke.SectionsThroughEpsilonPoints.GenThrough pd.w Out.DegPre.gtε (q.g.s x) (p.g.s (pd.xe x)) (spMap (GlobalTheory.IndefiniteRowSideFullHecke.SectionsThroughEpsilonPoints.fracMap g hg)) := by
  first | exact @GlobalTheory.QkPullDirect.isPullQk_iff | exact GlobalTheory.QkPullDirect.isPullQk_iff | (intros; apply GlobalTheory.QkPullDirect.isPullQk_iff <;> assumption)
end _root_.GlobalTheory.T
