-- Prove2me | solution 1 for RootFieldNumerics.Ii.additive_comb
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T14:58:45.743724+00:00
-- url     : https://prove2.me/submissions/eebb43a7-c1b0-4192-9e3a-a0d95549f760

import Mathlib
import Definitions.hex_23.hex_f7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterSt
import Definitions.hex_2f.hex_6d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_MultihomogeneousIdeals_ExistsUniqueStatement
import Definitions.hex_97.hex_c3.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_HeckeSectionsIsotropicCommutatorPairingPower
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterNamed
import Definitions.hex_7d.hex_0b.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_KleimanNefness_KleimanSt
import Definitions.hex_50.hex_4a.Def_Development_WeilBound_CoreStatements_FlagImmersions_CombLineSmoothConjInvariant
import Definitions.hex_f1.hex_4e.Def_Development_WeilBound_CoreStatements_FlagImmersions_IntersectionMultilinearOneSlot
import Theorems.hex_05.hex_28.Thm_RootFieldNumerics_Ii_additive_congr
import Theorems.hex_9e.hex_0d.Thm_RootFieldNumerics_Ii_combLine_single
import Theorems.hex_47.hex_ce.Thm_RootFieldNumerics_Ii_tensor_smooth
import Theorems.hex_05.hex_a0.Thm_RootFieldNumerics_combLine_smooth_conj_invariant


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo Filter Topology GlobalTheory.CompanionTheory.Ar.Top
open RootFieldNumerics
open RootFieldNumerics.Ii
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
namespace RootFieldNumerics.Ii
theorem _root_.solution (φ : HermLine ι → ℝ)
    (hφ : ∀ A B, IsSmoothHerm A → IsSmoothHerm B → φ (A.tensor B) = φ A + φ B)
    {J : Type} [Fintype J] (ℓ : J → HermLine ι) (hℓ : ∀ j, IsSmoothHerm (ℓ j)) (n : J → ℤ) :
    φ (combLine ℓ n) = ∑ j, (n j : ℝ) * φ (ℓ j) := by
  classical
  have hs : ∀ m, IsSmoothHerm (combLine ℓ m) := fun m => (combLine_smooth_conj_invariant K ι J ℓ m).1 hℓ
  let ψ : (J → ℤ) →+ ℝ := AddMonoidHom.mk' (fun m => φ (combLine ℓ m)) (fun m m' => by
    show φ _ = φ _ + φ _
    rw [← hφ _ _ (hs m) (hs m')]
    refine additive_congr φ hφ (hs _) (tensor_smooth (hs m) (hs m')) ?_ fun z hz => ?_
    · show ∑ i, (m + m') i • (ℓ i).a = ∑ i, m i • (ℓ i).a + ∑ i, m' i • (ℓ i).a
      simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
    · show ∏ i, (ℓ i).h z ^ (m + m') i = (∏ i, (ℓ i).h z ^ m i) * ∏ i, (ℓ i).h z ^ m' i
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun i _ => zpow_add₀ ((ℓ i).pos z hz).ne' _ _)
  have hn : n = ∑ j, n j • (Pi.single j 1 : J → ℤ) := by
    funext i
    simp [Finset.sum_apply, Pi.single_apply]
  show ψ n = _
  conv_lhs => rw [hn]
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_zsmul, zsmul_eq_mul]
  show _ * φ (combLine ℓ (Pi.single j 1)) = _
  rw [combLine_single]
end RootFieldNumerics.Ii
