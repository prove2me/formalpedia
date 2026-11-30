-- Prove2me | solution 1 for Formalism.MainNotions.G.WittFrameLocaliserOrders.bx_onTops_subst
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T20:39:15.380145+00:00
-- url     : https://prove2.me/submissions/da5f2d40-6111-42f8-a406-648732aaf11f

import Definitions.hex_a4.hex_dc.Def_Formalism_SharpRestriction_GrowthBounds_SourceCleaning
import Definitions.hex_c2.hex_39.Def_Formalism_PolynomialDimension_DetMulEqSumAdjugate
import Definitions.hex_d6.hex_41.Def_Formalism_SubspaceCounting_ChoiceOfTopsRefined
import Definitions.hex_14.hex_35.Def_Formalism_GrowthSums_LemmaATwoFactList
import Definitions.hex_05.hex_84.Def_Formalism_PolynomialDimension_FinalNum
import Definitions.hex_ee.hex_26.Def_Formalism_SharpRestriction_GrowthBounds_WittFrameLocaliserOrders
import Theorems.hex_56.hex_e4.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_subst_X_even
import Theorems.hex_3b.hex_e8.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_subst_X_odd
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.WittFrameLocaliserOrders
open Formalism.MainNotions.G Formalism.MainNotions.SourceCleaning
variable {p n' : ℕ} [Fact p.Prime] [NeZero n'] {O : Type} [CommRing O] [IsDomain O] [Algebra (WF p n') O] {k : ℕ}
namespace Formalism.MainNotions.G.WittFrameLocaliserOrders
theorem _root_.solution (w : O) {r : ℕ} (Fr : Frames n' r) (g : Matrix (Fin k) (Fin k) (WF p n'))
    {F : MvPolynomial (TV n' k) (KK O)} (hF : OnTops Fr F) : OnTops Fr (subst p n' O w n' r g F) := by
  have hX : ∀ v : TV n' k, v.1 ∈ Fr.TT →
      subst p n' O w n' r g (X v) ∈ supported (KK O) {v : TV n' k | v.1 ∈ Fr.TT} := by
    rintro ⟨s, c⟩ hv
    have hN : ∀ b : Fin k, newVar w r ((s, b) : TV n' k) ∈ supported (KK O) {v : TV n' k | v.1 ∈ Fr.TT} := fun b => by
      unfold newVar
      split_ifs
      · exact mul_mem (Subalgebra.algebraMap_mem _ _) (X_mem_supported.2 hv)
      · exact X_mem_supported.2 hv
    by_cases hs : Even s.val
    · rw [subst_X_even w r g s hs c]
      exact sum_mem fun b _ => mul_mem (hN b) (Subalgebra.algebraMap_mem _ _)
    · rw [subst_X_odd w r g s hs c]
      exact sum_mem fun b _ => mul_mem (hN b) (Subalgebra.algebraMap_mem _ _)
  have hmem : subst p n' O w n' r g F ∈ supported (KK O) {v : TV n' k | v.1 ∈ Fr.TT} := by
    rw [F.as_sum, map_sum]
    refine sum_mem fun d hd => ?_
    rw [monomial_eq, map_mul, Finsupp.prod, map_prod]
    refine mul_mem ?_ (prod_mem fun i hi => ?_)
    · have : subst p n' O w n' r g (C (F.coeff d)) = C (F.coeff d) := by
        unfold subst; exact (liftSubst p n' O w r (LLT n') g).commutes _
      rw [this]; exact Subalgebra.algebraMap_mem _ _
    · rw [map_pow]
      exact pow_mem (hX i (hF i ((mem_vars i).2 ⟨d, hd, hi⟩))) _
  intro v hv
  exact (mem_supported.1 hmem) (Finset.mem_coe.2 hv)
end Formalism.MainNotions.G.WittFrameLocaliserOrders
