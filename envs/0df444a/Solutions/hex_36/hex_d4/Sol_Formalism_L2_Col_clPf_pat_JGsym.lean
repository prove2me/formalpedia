-- Prove2me | solution 1 for Formalism.L2.Col.clPf_pat_JGsym
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T02:18:34.897026+00:00
-- url     : https://prove2.me/submissions/ac3c38cc-20a3-46a7-95c0-085dc538349b

import Definitions.hex_59.hex_c5.Def_Formalism_LocalToGlobal_Columns_ChainLawPhiA
import Definitions.hex_5d.hex_8d.Def_Formalism_LocalToGlobal_Columns_OcbTIntOfStab
import Definitions.hex_b1.hex_ff.Def_Formalism_LocalToGlobal_Columns_FirstUnfoldingEqZeroOfNotIntegral
import Definitions.hex_e2.hex_ce.Def_Formalism_LocalToGlobal_Columns_ChainLawPhiPf
import Theorems.hex_98.hex_b8.Thm_Formalism_L2_Col_reducedMatrix_parahoric_blockTriangular
import Theorems.hex_a0.hex_64.Thm_Formalism_L2_Col_reducedMatrix_parahoric_corner_zero
import Theorems.hex_c2.hex_cb.Thm_Formalism_L2_Col_reducedMatrix_parahoric_diag_one
import Theorems.hex_bd.hex_05.Thm_Formalism_L2_Col_reduction_frameEntry_eq_matrix
import Theorems.hex_b2.hex_8e.Thm_Formalism_L2_Col_symFPos_fIdx


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
variable {E K : Type} [Field E] [NumberField E] [StarRing E] [Field K] {P : HeightOneSpectrum (𝓞 E)} {q : ℕ}
namespace Formalism.L2.Col
theorem _root_.solution (hq : ((q : ℕ) : 𝓞 E) ∈ P.asIdeal) (hu : ((q : ℕ) : 𝓞 E) ∉ P.asIdeal ^ 2) {k₀ rS r t n c : ℕ}
    (hk : k₀ ≤ n) (hr : k₀ + rS < r) (hrN : r ≤ n + c) {γ : Sp E (n + c) ≃ₗ[E] Sp E (n + c)}
    (hγ : γ ∈ LocE.JGsym P q k₀ rS r t n c) :
    clPfPat k₀ rS r t (n + c) (n + c) (clPfRed P q k₀ c n c n γ.toLinearMap) := by
  refine ⟨fun p' hp' => ?_, fun p p' hp hp' hne hnz => ⟨hp, ?_, ?_⟩⟩
  · unfold clPfRed
    rw [reduction_frameEntry_eq_matrix hk (by omega) (by omega)]
    exact reducedMatrix_parahoric_diag_one hq hu hk hr hγ _ (by rw [symFPos_fIdx hk (by omega)]; exact hp')
  · by_contra hlt
    apply hnz
    unfold clPfRed
    rw [reduction_frameEntry_eq_matrix hk hp hp']
    refine reducedMatrix_parahoric_blockTriangular hq hu hk hr hγ ?_
    show betaExponentOfRanks k₀ rS r t (LocE.fPos k₀ c n (LocE.fIdx k₀ c n p')) < betaExponentOfRanks k₀ rS r t (LocE.fPos k₀ c n (LocE.fIdx k₀ c n p))
    rw [symFPos_fIdx hk hp', symFPos_fIdx hk hp]
    omega
  · rintro ⟨e1, e2⟩
    apply hnz
    unfold clPfRed
    rw [reduction_frameEntry_eq_matrix hk hp hp']
    exact reducedMatrix_parahoric_corner_zero hq hu hk hr hγ _ _ (by rw [symFPos_fIdx hk hp]; exact e2) (by rw [symFPos_fIdx hk hp']; exact e1)
end Formalism.L2.Col
