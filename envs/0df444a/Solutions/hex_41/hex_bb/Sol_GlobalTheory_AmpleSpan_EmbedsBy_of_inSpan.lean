-- Prove2me | solution 1 for GlobalTheory.AmpleSpan.EmbedsBy.of_inSpan
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T03:58:39.911324+00:00
-- url     : https://prove2.me/submissions/9b4a0f09-9000-422c-9760-719fd025264f

import Mathlib
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_c5.hex_88.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AmplePt
import Definitions.hex_66.hex_cb.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_SectionScalarValuation
import Definitions.hex_2d.hex_97.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_PolarizedAbelianEmbeddingBySections
import Theorems.hex_da.hex_f9.Thm_GlobalTheory_AmpleSpan_exists_isRatio
import Theorems.hex_f1.hex_f4.Thm_GlobalTheory_AmpleSpan_EmbedsBy_affine_and_surjective
import Theorems.hex_95.hex_21.Thm_GlobalTheory_AmpleSpan_iSup_nonzeroLocus_of_inSpan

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
namespace GlobalTheory.AmpleSpan
namespace EmbedsBy
theorem _root_.solution {f : X ⟶ Y} [IsAffine Y] [UniversallyClosed f] {H : LB X}
    {ι κ : Type} [Fintype ι] [Finite κ] {s : κ → LB.Sec H} (hs : EmbedsBy f s) {t : ι → LB.Sec H}
    (hst : ∀ j, InSpan f t (s j)) : EmbedsBy f t := by
  refine ⟨iSup_nonzeroLocus_of_inSpan hs.1 hst, fun i => ?_⟩
  obtain ⟨h₁, h₂⟩ := hs.affine_and_surjective hst (t i)
  choose r hr using fun l => exists_isRatio (t l) (t i)
  exact ⟨h₁, r, hr, h₂ r hr⟩
end EmbedsBy
end GlobalTheory.AmpleSpan
