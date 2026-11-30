-- Prove2me | solution 1 for GlobalTheory.AmpleSpan.isCompact_nonzeroLocus
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T09:11:53.453413+00:00
-- url     : https://prove2.me/submissions/afa94c86-5e92-4e67-911d-fd7dc2857749

import Mathlib
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_c5.hex_88.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AmplePt
import Definitions.hex_66.hex_cb.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_SectionScalarValuation
import Definitions.hex_2d.hex_97.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_PolarizedAbelianEmbeddingBySections
import Theorems.hex_da.hex_f9.Thm_GlobalTheory_AmpleSpan_exists_isRatio
import Theorems.hex_35.hex_9f.Thm_GlobalTheory_AmpleSpan_IsRatio_basicOpen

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
theorem _root_.solution {H : LB X} {κ : Type} [Finite κ] (s : κ → LB.Sec H)
    (hcov : ⨆ j, nonzeroLocus (s j) = ⊤) (haff : ∀ j, IsAffineOpen (nonzeroLocus (s j)))
    (t₀ : LB.Sec H) : IsCompact (nonzeroLocus t₀ : Set X) := by
  have e : nonzeroLocus t₀ = ⨆ j, nonzeroLocus (s j) ⊓ nonzeroLocus t₀ := by
    rw [← iSup_inf_eq, hcov, top_inf_eq]
  rw [e, Opens.coe_iSup]
  refine isCompact_iUnion fun j => ?_
  obtain ⟨σ, hσ⟩ := exists_isRatio t₀ (s j)
  rw [← hσ.basicOpen]
  exact ((haff j).basicOpen σ).isCompact
end GlobalTheory.AmpleSpan
