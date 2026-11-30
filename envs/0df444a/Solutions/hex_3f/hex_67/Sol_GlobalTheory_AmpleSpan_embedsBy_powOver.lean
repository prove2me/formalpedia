-- Prove2me | solution 1 for GlobalTheory.AmpleSpan.embedsBy_powOver
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T12:07:09.823687+00:00
-- url     : https://prove2.me/submissions/3bb9292e-686e-4b3f-984b-b626548ba6cc

import Mathlib
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_c5.hex_88.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AmplePt
import Definitions.hex_66.hex_cb.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_SectionScalarValuation
import Definitions.hex_2d.hex_97.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_PolarizedAbelianEmbeddingBySections
import Theorems.hex_62.hex_1d.Thm_GlobalTheory_AmpleSpan_veryAmpleAt_iff
import Theorems.hex_cb.hex_1a.Thm_GlobalTheory_AmpleSpan_embedsBy_powOver_of_inSpan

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
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.AmpleSpan
open ReciprocityTheory.ChartRestriction.G.H1 ReciprocityTheory.ChartRestriction.G.DVR
variable {X X' Y Y' Z : Scheme.{0}}
variable {S : Scheme.{0}} (A : Over S) [GrpObj A] {L : LB A.left} {N : ℕ}
namespace GlobalTheory.AmpleSpan
theorem _root_.solution [UniversallyClosed A.hom] (hA : VeryAmpleAt A L N) {U : S.Opens}
    (hU : IsAffineOpen U) {ι : Type} [Fintype ι] (t : ι → LB.Sec (powOver A L U N))
    (ht : ∀ s, InSpan (A.hom ∣_ U) t s) : EmbedsBy (A.hom ∣_ U) t := by
  obtain ⟨M, s, hs⟩ := (veryAmpleAt_iff A L N).1 hA U hU
  exact embedsBy_powOver_of_inSpan A hU hs t fun j => ht _
end GlobalTheory.AmpleSpan
