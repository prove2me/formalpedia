-- Prove2me | solution 1 for Formalism.MainNotions.ColumnSystems.Pf.fock_mul_disj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T20:25:57.440956+00:00
-- url     : https://prove2.me/submissions/6b9d86c9-ffc1-4692-99f0-39c799ae4ba5

import Definitions.hex_ef.hex_89.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_FtFockZeroLeft
import Definitions.hex_07.hex_69.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_OtherStart
import Definitions.hex_19.hex_dd.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_IoBlockSupported
import Theorems.hex_fd.hex_5b.Thm_Formalism_MainNotions_ColumnSystems_Pf_fock_sum_left
import Theorems.hex_32.hex_46.Thm_Formalism_MainNotions_ColumnSystems_Pf_fock_sum_right
import Theorems.hex_7c.hex_d6.Thm_Formalism_MainNotions_ColumnSystems_Pf_supp_of_supported
import Theorems.hex_69.hex_4a.Thm_Formalism_MainNotions_ColumnSystems_Pf_fock_mono_disj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G Formalism.MainNotions.G.GLWeightTheory MvPolynomial
variable {K : Type} [Field K] {σ : Type}
namespace Formalism.MainNotions.ColumnSystems.Pf
theorem _root_.solution {A B : Set σ} (hAB : Disjoint A B) {F1 G1 F2 G2 : MvPolynomial σ K}
    (hF1 : F1 ∈ supported K A) (hG1 : G1 ∈ supported K A) (hF2 : F2 ∈ supported K B) (hG2 : G2 ∈ supported K B) :
    fock (F1 * F2) (G1 * G2) = fock F1 G1 * fock F2 G2 := by
  classical
  have e : ∀ (F G : MvPolynomial σ K), fock F G =
      ∑ a ∈ F.support, ∑ a' ∈ G.support, fock (monomial a (F.coeff a)) (monomial a' (G.coeff a')) := by
    intro F G
    conv_lhs => rw [F.as_sum, G.as_sum]
    rw [fock_sum_left]
    exact Finset.sum_congr rfl fun a _ => fock_sum_right _ _ _
  have hprod : ∀ (P Q : MvPolynomial σ K), P * Q =
      ∑ a ∈ P.support, ∑ b ∈ Q.support, monomial a (P.coeff a) * monomial b (Q.coeff b) := by
    intro P Q
    conv_lhs => rw [P.as_sum, Q.as_sum]
    rw [Finset.sum_mul_sum]
  calc fock (F1 * F2) (G1 * G2)
      = ∑ a ∈ F1.support, ∑ b ∈ F2.support, ∑ a' ∈ G1.support, ∑ b' ∈ G2.support,
          fock (monomial a (F1.coeff a) * monomial b (F2.coeff b))
            (monomial a' (G1.coeff a') * monomial b' (G2.coeff b')) := by
        rw [hprod F1 F2, hprod G1 G2, fock_sum_left]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [fock_sum_left]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [fock_sum_right]
        exact Finset.sum_congr rfl fun a' _ => fock_sum_right _ _ _
    _ = ∑ a ∈ F1.support, ∑ a' ∈ G1.support, ∑ b ∈ F2.support, ∑ b' ∈ G2.support,
          fock (monomial a (F1.coeff a)) (monomial a' (G1.coeff a')) *
            fock (monomial b (F2.coeff b)) (monomial b' (G2.coeff b')) := by
        refine Finset.sum_congr rfl fun a ha => ?_
        rw [Finset.sum_comm (s := F2.support) (t := G1.support)]
        refine Finset.sum_congr rfl fun a' ha' => Finset.sum_congr rfl fun b hb =>
          Finset.sum_congr rfl fun b' hb' => ?_
        exact fock_mono_disj hAB (supp_of_supported hF1 ha) (supp_of_supported hG1 ha')
          (supp_of_supported hF2 hb) (supp_of_supported hG2 hb') _ _ _ _
    _ = fock F1 G1 * fock F2 G2 := by
        rw [e F1 G1, e F2 G2, Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun a' _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [Finset.mul_sum]
end Formalism.MainNotions.ColumnSystems.Pf
