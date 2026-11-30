-- Prove2me | solution 1 for Formalism.MainNotions.G.Joints.PlaneGramSpan.idx_finite
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T20:37:26.064065+00:00
-- url     : https://prove2.me/submissions/d08dee98-0dda-472b-b1f2-44ffc8eeeae0

import Definitions.hex_b0.hex_27.Def_Formalism_SharpRestriction_GrowthBounds_Lemma5aAt
import Definitions.hex_f1.hex_3d.Def_Formalism_SharpRestriction_GrowthBounds_ProjectionOfIsotypicDecomposition
import Definitions.hex_ec.hex_c5.Def_Formalism_SharpRestriction_GrowthBounds_Joints
import Definitions.hex_ef.hex_5e.Def_Formalism_SharpRestriction_GrowthBounds_ValuationLowestDegreeMapFractionField
import Definitions.hex_89.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CardFilterValLt
import Definitions.hex_5f.hex_1c.Def_Formalism_SharpRestriction_GrowthBounds_MonomialOrderSegments_BrSpanG
import Theorems.hex_4e.hex_06.Thm_Formalism_MainNotions_G_Joints_PlaneGramSpan_polSet_finite
import Theorems.hex_04.hex_05.Thm_Formalism_MainNotions_G_Joints_PlaneGramSpan_psiO_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset
open Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.Joints Formalism.MainNotions.G.Joints.PlaneGramSpan
open Formalism.MainNotions.G Formalism.MainNotions.G.Joints
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
namespace Formalism.MainNotions.G.Joints.PlaneGramSpan
theorem _root_.solution (h3a : Formalism.MainNotions.PlaneGramData.PathColumnBasisAtRing O) (N r : ℕ) [NeZero r] (LL : Letters (Fin N)) (d : Fin N → ℕ) :
    Finite (Idx N r LL d) := by
  have hli := (h3a N r LL d).1
  set W : Submodule O (MvPolynomial (Fin N × Fin r) O) :=
    Submodule.span O ((fun m => monomial m (1 : O)) '' {m : Fin N × Fin r →₀ ℕ | ∀ i, multideg m i = d i}) with hW
  have hN : IsNoetherian O W := isNoetherian_of_fg_of_noetherian W (Submodule.fg_span ((polSet_finite d).image _))
  have hsub : ∀ F ∈ Pol O r d, F ∈ W := by
    intro F hF
    rw [← F.support_sum_monomial_coeff]
    refine Submodule.sum_mem _ fun m hm => ?_
    have h1 : monomial m (F.coeff m) = F.coeff m • monomial m (1 : O) := by
      rw [smul_monomial, smul_eq_mul, mul_one]
    rw [h1]
    refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨m, ?_, rfl⟩)
    exact ((mem_restrictSupport_iff O).1 hF) (Finset.mem_coe.2 hm)
  have hli' : LinearIndependent O (fun x : Idx N r LL d =>
      (⟨Psi O x.1.1.mu x.1.2, hsub _ (psiO_mem h3a x)⟩ : W)) :=
    LinearIndependent.of_comp W.subtype hli
  exact hli'.finite_of_isNoetherian
end Formalism.MainNotions.G.Joints.PlaneGramSpan
