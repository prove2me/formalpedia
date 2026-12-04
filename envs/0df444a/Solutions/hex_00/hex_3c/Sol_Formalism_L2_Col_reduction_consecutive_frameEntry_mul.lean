-- Prove2me | solution 1 for Formalism.L2.Col.reduction_consecutive_frameEntry_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T02:12:15.783491+00:00
-- url     : https://prove2.me/submissions/585fa066-ec69-46df-b1bc-e3b1cadeab97

import Definitions.hex_89.hex_bf.Def_Formalism_LocalToGlobal_Columns_ChainOneB
import Definitions.hex_af.hex_b8.Def_Formalism_LocalToGlobal_Columns_ColumnsProofs_ChainCounts
import Definitions.hex_3b.hex_d1.Def_Formalism_LocalToGlobal_Columns_StdBasisFlagSubmoduleOfBlockTriangular
import Theorems.hex_0e.hex_e4.Thm_Formalism_L2_Col_frameIndex_framePos
import Theorems.hex_e5.hex_f5.Thm_Formalism_L2_Col_reducedMatrix_mul
import Theorems.hex_bd.hex_05.Thm_Formalism_L2_Col_reduction_frameEntry_eq_matrix
import Theorems.hex_98.hex_b8.Thm_Formalism_L2_Col_reducedMatrix_parahoric_blockTriangular
import Theorems.hex_c2.hex_cb.Thm_Formalism_L2_Col_reducedMatrix_parahoric_diag_one
import Theorems.hex_a0.hex_64.Thm_Formalism_L2_Col_reducedMatrix_parahoric_corner_zero
import Theorems.hex_8d.hex_ee.Thm_Formalism_L2_Col_consecutive_beta_cases
import Theorems.hex_02.hex_ee.Thm_Formalism_ELL_FormalGroupQuadraticJets_hb
import Theorems.hex_ac.hex_e8.Thm_Formalism_L2_Col_SameAt_symm
import Theorems.hex_0f.hex_1a.Thm_Formalism_L2_Col_SameAt_trans
import Theorems.hex_d9.hex_6a.Thm_Formalism_L2_Col_ciQ_ne_zero
import Theorems.hex_af.hex_6f.Thm_Formalism_L2_Col_symFIdx_lt
import Theorems.hex_b2.hex_8e.Thm_Formalism_L2_Col_symFPos_fIdx
import Theorems.hex_3b.hex_41.Thm_Formalism_L2_Ker_Cong1_symm
import Theorems.hex_dc.hex_65.Thm_Formalism_L2_Th1_H_IsQuadFn0_symm
import Theorems.hex_07.hex_ef.Thm_Formalism_L2_Th1_H_IsQuadFn_symm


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
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV
variable {E : Type} [Field E] [NumberField E] [StarRing E] {P : HeightOneSpectrum (𝓞 E)} {q : ℕ}
namespace Formalism.L2.Col
theorem _root_.solution (hq : ((q : ℕ) : 𝓞 E) ∈ P.asIdeal) (hu : ((q : ℕ) : 𝓞 E) ∉ P.asIdeal ^ 2) {k₀ rS r t n c : ℕ}
    (hk : k₀ ≤ n) (hr : k₀ + rS < r) (hrN : r ≤ n + c) {κ κ' : Sp E (n + c) ≃ₗ[E] Sp E (n + c)}
    (hκ : κ ∈ LocE.JGsym P q k₀ rS r t n c) (hκ' : κ' ∈ LocE.JGsym P q k₀ rS r t n c) {p : ℕ} (hp1 : p + 1 < r)
    (hcons : symIdx k₀ rS (p + 1) = symIdx k₀ rS p + 1 ∨ p + 1 = k₀ + rS) :
    redP P (LocE.entB q k₀ c n c n (fun i => i + 1) (fun i => i + 1) (κ * κ').toLinearMap p (p + 1)) =
      redP P (LocE.entB q k₀ c n c n (fun i => i + 1) (fun i => i + 1) κ.toLinearMap p (p + 1)) +
        redP P (LocE.entB q k₀ c n c n (fun i => i + 1) (fun i => i + 1) κ'.toLinearMap p (p + 1)) := by
  have hq0 := ciQ_ne_zero hu
  have hp : p < n + c := by omega
  have hp' : p + 1 < n + c := by omega
  rw [reduction_frameEntry_eq_matrix hk hp hp', reduction_frameEntry_eq_matrix hk hp hp', reduction_frameEntry_eq_matrix hk hp hp', reducedMatrix_mul hq0 hκ.1 hκ'.1, Matrix.mul_apply]
  have hpa : LocE.fPos k₀ c n (LocE.fIdx k₀ c n p) = p := symFPos_fIdx hk hp
  have hpb : LocE.fPos k₀ c n (LocE.fIdx k₀ c n (p + 1)) = p + 1 := symFPos_fIdx hk hp'
  generalize ha : (⟨LocE.fIdx k₀ c n p, symFIdx_lt hk hp⟩ : Fin (n + c)) = a
  generalize hb : (⟨LocE.fIdx k₀ c n (p + 1), symFIdx_lt hk hp'⟩ : Fin (n + c)) = b
  have hpa' : LocE.fPos k₀ c n a.1 = p := by rw [← ha]; exact hpa
  have hpb' : LocE.fPos k₀ c n b.1 = p + 1 := by rw [← hb]; exact hpb
  have hab : a ≠ b := by
    intro h
    rw [h, hpb'] at hpa'
    omega
  rw [Fintype.sum_eq_add a b hab ?_]
  · rw [reducedMatrix_parahoric_diag_one hq hu hk hr hκ a (by rw [hpa']; omega), reducedMatrix_parahoric_diag_one hq hu hk hr hκ' b (by rw [hpb']; omega), one_mul,
      mul_one, add_comm]
  · intro x ⟨hxa, hxb⟩
    have hBk := reducedMatrix_parahoric_blockTriangular hq hu hk hr hκ
    have hBk' := reducedMatrix_parahoric_blockTriangular hq hu hk hr hκ'
    by_cases h1 : betaExponentOfRanks k₀ rS r t (LocE.fPos k₀ c n x.1) < betaExponentOfRanks k₀ rS r t (LocE.fPos k₀ c n a.1)
    · rw [hBk h1, zero_mul]
    by_cases h2 : betaExponentOfRanks k₀ rS r t (LocE.fPos k₀ c n b.1) < betaExponentOfRanks k₀ rS r t (LocE.fPos k₀ c n x.1)
    · rw [hBk' h2, mul_zero]
    rw [hpa'] at h1
    rw [hpb'] at h2
    rcases consecutive_beta_cases hr hp1 hcons (not_lt.1 h1) (not_lt.1 h2) with h | h | ⟨h3, h4⟩
    · exact absurd (Fin.ext ((frameIndex_framePos hk x.2).symm.trans (by rw [h, ← hpa', frameIndex_framePos hk a.2]))) hxa
    · exact absurd (Fin.ext ((frameIndex_framePos hk x.2).symm.trans (by rw [h, ← hpb', frameIndex_framePos hk b.2]))) hxb
    · rw [reducedMatrix_parahoric_corner_zero hq hu hk hr hκ' x b h3 (by rw [hpb', h4]), mul_zero]
end Formalism.L2.Col
