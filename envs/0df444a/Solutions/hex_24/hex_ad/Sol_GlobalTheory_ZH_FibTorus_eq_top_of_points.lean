-- Prove2me | solution 1 for GlobalTheory.ZH.FibTorus.eq_top_of_points
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T23:00:19.202192+00:00
-- url     : https://prove2.me/submissions/b6fdb058-dfcd-4e82-920b-3868b6147695

import Mathlib
import Definitions.hex_16.hex_d7.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_BaseFacts
import Definitions.hex_3c.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_IsAffineSplitTorusLeft
import Definitions.hex_08.hex_41.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_CompanionTheory
import Definitions.hex_1a.hex_96.Def_Development_AbelianVarietyTheory_Statements_SemistableTorsion_UTorsSt
import Definitions.hex_4a.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsUniqueIsRatio
import Definitions.hex_2c.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_IsClosedImmersionBySectionsOfSpan
import Definitions.hex_fd.hex_13.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsClosedImmersionAbelianPartBundleStatement
import Definitions.hex_d2.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_IsPartPartSec
import Definitions.hex_30.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_EqOfWeightEq
import Definitions.hex_67.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsPureWeightSectionNeZeroAtStatement
import Definitions.hex_d3.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsPointTranslatePure
import Definitions.hex_00.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsBasisUniqueMinAndSumsSeparated
import Definitions.hex_1e.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExistsIsPowGrpSplitTorus
import Definitions.hex_1c.hex_09.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_NonemptyTorusExtensionOfIsGt
import Definitions.hex_c6.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsTorusActionWeightedCharts
import Theorems.hex_d0.hex_90.Thm_GlobalTheory_isSemiAbelian_of_isGt


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open ReciprocityTheory.ChartRestriction.G.Out GlobalTheory.ZH Classical
attribute [local instance] SplitExt.free SplitExt.finite MvPolynomial.gradedAlgebra
noncomputable section
open GlobalTheory GlobalTheory.ZH GlobalTheory.ZH.FibTorus
open GlobalTheory.ZJ
variable {k : Type} [Field k] (Φ : FibPre k)
namespace GlobalTheory.ZH.FibTorus
theorem _root_.solution [IsAlgClosed k] (U : Φ.G.left.Opens) (h : ∀ x : Φ.Pt, ⊤ ≤ x.left ⁻¹ᵁ U) : U = ⊤ := by
  have hG := isSemiAbelian_of_isGt _ Φ.E Φ.G ⟨Φ.D⟩
  have := hG.smooth
  have := hG.quasiCompact
  have : CompactSpace Φ.G.left := QuasiCompact.compactSpace_of_compactSpace Φ.G.hom
  by_contra hne
  have hn : ((U : Set Φ.G.left)ᶜ).Nonempty := by
    rw [Set.nonempty_compl]
    exact fun e => hne (TopologicalSpace.Opens.ext e)
  obtain ⟨x, hxU, hx⟩ := U.isOpen.isClosed_compl.exists_closed_singleton hn
  have h0 := h (Over.homMk (pointOfClosedPoint (K := k) Φ.G.hom x hx) (pointOfClosedPoint_comp (K := k) Φ.G.hom x hx))
  have : pointOfClosedPoint (K := k) Φ.G.hom x hx (IsLocalRing.closedPoint k) ∈ U :=
    h0 (x := IsLocalRing.closedPoint k) trivial
  exact hxU ((pointOfClosedPoint_apply (K := k) Φ.G.hom x hx (IsLocalRing.closedPoint k)) ▸ this)
end GlobalTheory.ZH.FibTorus
