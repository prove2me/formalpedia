-- Prove2me | solution 1 for GlobalTheory.AmpleSpan.exists_embedsBy_of_isPullback
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T09:33:51.672965+00:00
-- url     : https://prove2.me/submissions/7394edc6-d3e5-4629-a313-25b85a8c6891

import Mathlib
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_c5.hex_88.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AmplePt
import Definitions.hex_66.hex_cb.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_SectionScalarValuation
import Definitions.hex_2d.hex_97.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_PolarizedAbelianEmbeddingBySections
import Theorems.hex_62.hex_1d.Thm_GlobalTheory_AmpleSpan_veryAmpleAt_iff
import Theorems.hex_76.hex_92.Thm_GlobalTheory_AmpleSpan_existsUnique_secScal
import Theorems.hex_93.hex_ee.Thm_GlobalTheory_AmpleSpan_InSpan_secScal
import Theorems.hex_fc.hex_74.Thm_GlobalTheory_AmpleSpan_EmbedsBy_secScal
import Theorems.hex_1e.hex_d4.Thm_GlobalTheory_AmpleSpan_formEq_const
import Theorems.hex_2e.hex_49.Thm_GlobalTheory_AmpleSpan_exists_isPullback_restrict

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
theorem _root_.solution (hL : L.IsLB) (hA : VeryAmpleAt A L N) {U : S.Opens}
    (hU : IsAffineOpen U) [IsAffine Y'] {φ : X' ⟶ A.left} {f' : X' ⟶ Y'} {g : Y' ⟶ U.toScheme}
    (sq : IsPullback φ f' A.hom (g ≫ U.ι)) {K : Type} [Fintype K] {ε : K → ℤ}
    (hε : ∑ k, ε k = N) :
    ∃ M : ℕ, ∃ s : Fin (M + 1) → LB.Sec (LB.LinComb L (fun _ : K => φ) ε), EmbedsBy f' s := by
  have : IsAffine U := hU
  obtain ⟨M, s, hs⟩ := (veryAmpleAt_iff A L N).1 hA U hU
  obtain ⟨h, e, sq'⟩ := exists_isPullback_restrict A sq
  choose s' hs' _ using fun i => existsUnique_secScal hL (φ := fun _ : Fin N => (A.hom ⁻¹ᵁ U).ι)
    (ε := fun _ => 1) (h := h) (formEq_const (K' := K) (ε' := ε) e (by simp [hε])) (s i)
  exact ⟨M, s', EmbedsBy.secScal hL sq' hs hs'⟩
end GlobalTheory.AmpleSpan
