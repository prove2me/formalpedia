-- Prove2me | solution 1 for GlobalTheory.LKCountComm.core_count_of_commensurable
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-05T23:52:08.760636+00:00
-- url     : https://prove2.me/submissions/20c7bed7-6d7c-41e9-8a0f-352ac29e297a

import Mathlib
import Definitions.hex_f3.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsRootSelectionUnitaryRankOne
import Definitions.hex_13.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RelIndexNeZeroOpenCompact
import Definitions.hex_39.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VolEqIdxRatio
import Definitions.hex_d1.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KottwitzPointCountOneClassCommensurable
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_dc.hex_92.Thm_Formalism_L2_DIV_IsAbsIrrChar_conj
import Theorems.hex_c9.hex_9d.Thm_Formalism_L2_Host_Frame_conj
import Theorems.hex_3d.hex_dc.Thm_GlobalTheory_CuspRep_CG_HasSat_card
import Theorems.hex_13.hex_f4.Thm_GlobalTheory_LFun_HasSatGL_card
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_8f.hex_e9.Thm_GlobalTheory_LKCountPoint_fold_sum
import Theorems.hex_d1.hex_ff.Thm_GlobalTheory_LKCountPoint_map_conj_inf_of_mem
import Theorems.hex_d1.hex_a5.Thm_GlobalTheory_LKCountPoint_map_conj_map_conj
import Theorems.hex_19.hex_d0.Thm_GlobalTheory_LKCountPoint_massC_ne_zero_of_ne
import Theorems.hex_a5.hex_70.Thm_GlobalTheory_LKCountPoint_relIndex_inf_inf_ne_zero
import Theorems.hex_53.hex_e8.Thm_GlobalTheory_LKCount_MassChange_massC_mul_vol
import Theorems.hex_ff.hex_bb.Thm_GlobalTheory_LKCount_vol_conj_eq_one_of_massC_ne_zero
import Theorems.hex_c3.hex_3f.Thm_P2M_GlobalTheory_IdemSupport_Comparison__conj_4f83c64c4ad3
import Theorems.hex_18.hex_76.Thm_P2M_GlobalTheory_UnitaryHeckeBaseChange_Comparison__conj_19ccfbdd0c08


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid GlobalTheory.LKCount
open scoped TensorProduct Classical
noncomputable section
open GlobalTheory GlobalTheory.LKCountComm
variable {G : Type} [Group G]
namespace GlobalTheory.LKCountComm
theorem _root_.solution (Γ' T K : Subgroup G) (F : G → ℂ) (hΓT : Γ' ≤ T)
    (hK : ∀ x : G, (K.map (MulAut.conj x).toMonoidHom).Commensurable K)
    (hF : ∀ t ∈ T, ∀ x, ∀ k ∈ K, F (t * x * k) = F x)
    (hfin : ∀ x : G, ((Γ' ⊓ K.map (MulAut.conj x).toMonoidHom : Subgroup G) : Set G).Finite)
    (hsupp : {q : DoubleCoset.Quotient (Γ' : Set G) (K : Set G) | F (Quotient.out q) ≠ 0}.Finite) :
    (∑ᶠ q : DoubleCoset.Quotient (Γ' : Set G) (K : Set G),
        ((Nat.card (Γ' ⊓ K.map (MulAut.conj (Quotient.out q)).toMonoidHom : Subgroup G) : ℕ) : ℂ)⁻¹ *
          F (Quotient.out q) =
      ((massC Γ' T (T ⊓ K) : ℚ) : ℂ) *
        ∑ᶠ y : DoubleCoset.Quotient (T : Set G) (K : Set G),
          ((vol (T ⊓ K) (T ⊓ K.map (MulAut.conj (Quotient.out y)).toMonoidHom) : ℚ) : ℂ)⁻¹ *
            F (Quotient.out y)) ∧
    ((∃ q : DoubleCoset.Quotient (Γ' : Set G) (K : Set G), F (Quotient.out q) ≠ 0) →
      ∀ t ∈ T, vol (T ⊓ K) ((T ⊓ K).map (MulAut.conj t).toMonoidHom) = 1) := by
  have hri1 : ∀ y, (T ⊓ K).relIndex (T ⊓ K.map (MulAut.conj y).toMonoidHom) ≠ 0 := fun y =>
    GlobalTheory.LKCountPoint.relIndex_inf_inf_ne_zero T (hK y).2
  have hri2 : ∀ y, (T ⊓ K.map (MulAut.conj y).toMonoidHom).relIndex (T ⊓ K) ≠ 0 := fun y =>
    GlobalTheory.LKCountPoint.relIndex_inf_inf_ne_zero T (hK y).1
  have hfinC : ∀ t ∈ T, ((Γ' ⊓ (T ⊓ K).map (MulAut.conj t).toMonoidHom : Subgroup G) : Set G).Finite :=
    fun t _ => (hfin t).subset (SetLike.coe_subset_coe.2 (inf_le_inf_left _ (Subgroup.map_mono inf_le_right)))
  have hfinY : ∀ y, ∀ t ∈ T,
      ((Γ' ⊓ (T ⊓ K.map (MulAut.conj y).toMonoidHom).map (MulAut.conj t).toMonoidHom : Subgroup G) : Set G).Finite :=
    fun y t _ => (hfin (t * y)).subset (SetLike.coe_subset_coe.2 (inf_le_inf_left _ (by
      rw [← GlobalTheory.LKCountPoint.map_conj_map_conj]; exact Subgroup.map_mono inf_le_right)))
  have hmc : ∀ y, massC Γ' T (T ⊓ K.map (MulAut.conj y).toMonoidHom) *
      vol (T ⊓ K) (T ⊓ K.map (MulAut.conj y).toMonoidHom) = massC Γ' T (T ⊓ K) := fun y =>
    GlobalTheory.LKCount.MassChange.massC_mul_vol Γ' T (T ⊓ K) (T ⊓ K.map (MulAut.conj y).toMonoidHom) inf_le_left inf_le_left
      (hri1 y) (hri2 y) hfinC (hfinY y)
  have hvol : ∀ y, vol (T ⊓ K) (T ⊓ K.map (MulAut.conj y).toMonoidHom) ≠ 0 := fun y => by
    unfold vol; exact div_ne_zero (by exact_mod_cast hri1 y) (by exact_mod_cast hri2 y)
  refine ⟨?_, ?_⟩
  · rw [GlobalTheory.LKCountPoint.fold_sum Γ' T K F hΓT hF hfin hsupp, mul_finsum]
    refine finsum_congr fun y => ?_
    have hv' : ((vol (T ⊓ K) (T ⊓ K.map (MulAut.conj (Quotient.out y)).toMonoidHom) : ℚ) : ℂ) ≠ 0 := by
      exact_mod_cast hvol (Quotient.out y)
    rw [← hmc (Quotient.out y)]
    push_cast
    rw [mul_assoc, mul_inv_cancel_left₀ hv']
  · rintro ⟨q₀, hq₀⟩ t ht
    have hmC : massC Γ' T (T ⊓ K) ≠ 0 := by
      rw [← hmc (Quotient.out q₀)]
      exact mul_ne_zero (GlobalTheory.LKCountPoint.massC_ne_zero_of_ne Γ' T K F hΓT hF hfin hsupp _ hq₀) (hvol _)
    refine GlobalTheory.LKCount.vol_conj_eq_one_of_massC_ne_zero Γ' T (T ⊓ K) t ht inf_le_left ?_ ?_ hfinC ?_ hmC
    · rw [GlobalTheory.LKCountPoint.map_conj_inf_of_mem ht K]; exact hri1 t
    · rw [GlobalTheory.LKCountPoint.map_conj_inf_of_mem ht K]; exact hri2 t
    · intro s hs
      rw [GlobalTheory.LKCountPoint.map_conj_map_conj]
      exact hfinC (s * t) (T.mul_mem hs ht)
end GlobalTheory.LKCountComm
