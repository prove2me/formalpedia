-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Kleiman_VeryAmplePow_isVeryAmpleBy_mono_07d9c038b414
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T21:37:27.018864+00:00
-- url     : https://prove2.me/submissions/2d182093-70e1-466e-b7a7-078258699727

import Mathlib
import Definitions.hex_1e.hex_4a.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_VeryAmplePowSt
import Definitions.hex_24.hex_9e.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_TwistAlg
import Definitions.hex_d3.hex_23.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PVeryAmplePow
import Theorems.hex_06.hex_21.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_VeryAmplePow_range_mono_8b0a9ce9a67e
import Theorems.hex_d5.hex_65.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_VeryAmplePow_mono_mem_54d5c115769d
import Theorems.hex_8b.hex_bb.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_VeryAmplePow_mono_succ_dcafe66babb5
import Theorems.hex_c2.hex_8e.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_VeryAmplePow_mono_cons_b5d5a12597eb
import Theorems.hex_74.hex_f7.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_VeryAmplePow_ampleChart_le_d91de9c924f5
import Theorems.hex_a5.hex_c3.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SubSystem_pow_sub_25f1e2a30df9


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Kleiman
open MvPolynomial Pointwise
noncomputable section
universe u w
open GroundTheory.Heights₂.Heights.Kleiman.VeryAmplePow
variable {S : Type u} [CommRing S] {Ω : Type w} [Field Ω] [Algebra S Ω] {N : ℕ}
  {x : Fin (N + 1) → Ω}
namespace GroundTheory.Heights₂.Heights.Kleiman.VeryAmplePow
theorem _root_.solution {H : SubSystem S x Ω} {r j : ℕ} {h : Fin (r + 1) → Ω}
    (hv : IsVeryAmpleBy H h) {m : ℕ} (E : (Fin (j + 1) → Fin (r + 1)) ≃ Fin (m + 1)) :
    IsVeryAmpleBy (H.pow (j + 1)) (fun k => mono h (E.symm k)) := by
  have hH : ∀ l I, h l ∈ H.sub I := fun l I => (Submodule.mem_iInf _).mp (hv.mem_secs l) I
  have hgen : ∀ k w', mono h w' / mono h (E.symm k) ∈
      ampleBase (S := S) (fun k => mono h (E.symm k)) k :=
    fun k w' => Algebra.subset_adjoin ⟨E w', by simp⟩
  refine ⟨fun k => ?_, fun I => ?_, fun k hk => ?_, fun k hk => ?_⟩
  · exact (Submodule.mem_iInf _).mpr fun I => by
      rw [Submodule.restrictScalars_mem, SubSystem.pow_sub]
      exact mono_mem hH _ I
  · change Submodule.span _ (Set.range (mono h ∘ E.symm)) = _
    rw [EquivLike.range_comp, range_mono, ← Submodule.span_pow, hv.generates I, SubSystem.pow_sub]
  · have hk' : mono h (E.symm k) ≠ 0 := hk
    rw [mono_succ] at hk'
    have hl : h (E.symm k 0) ≠ 0 := left_ne_zero_of_mul hk'
    have hq : mono h (Fin.tail (E.symm k)) ≠ 0 := right_ne_zero_of_mul hk'
    intro a ha
    have hI : ∀ I, ∃ n, a * mono h (E.symm k) ^ n ∈ H.sub I ^ ((j + 1) * n) := fun I => by
      obtain ⟨n, hn⟩ := Set.mem_iInter.mp ha I
      refine ⟨n, ?_⟩
      rwa [SubSystem.pow_sub, SubSystem.pow_sub, one_mul, ← pow_mul] at hn
    choose nI hnI using hI
    classical
    have hn0 : ∀ I, a * mono h (E.symm k) ^ (∑ I', nI I') ∈ H.sub I ^ ((j + 1) * ∑ I', nI I') :=
      fun I => by
        obtain ⟨d, hd⟩ : ∃ d, ∑ I', nI I' = nI I + d :=
          ⟨_, (Nat.add_sub_cancel' (Finset.single_le_sum (fun _ _ => Nat.zero_le _)
            (Finset.mem_univ I))).symm⟩
        rw [hd, pow_add, ← mul_assoc, mul_add, pow_add]
        exact Submodule.mul_mem_mul (hnI I)
          (by rw [pow_mul]; exact Submodule.pow_mem_pow _ (mono_mem hH _ I) d)
    have hb : a * (mono h (E.symm k) / h (E.symm k 0) ^ (j + 1)) ^ (∑ I', nI I') ∈
        ampleRing H 1 (h (E.symm k 0)) := Set.mem_iInter.mpr fun I => ⟨(j + 1) * ∑ I', nI I', by
      rw [SubSystem.pow_sub, one_mul]
      have : a * (mono h (E.symm k) / h (E.symm k 0) ^ (j + 1)) ^ (∑ I', nI I') *
          h (E.symm k 0) ^ ((j + 1) * ∑ I', nI I') = a * mono h (E.symm k) ^ (∑ I', nI I') := by
        rw [pow_mul, div_pow, mul_assoc, div_mul_cancel₀ _ (pow_ne_zero _ (pow_ne_zero _ hl))]
      rw [this]
      exact hn0 I⟩
    have hbase : ampleBase (S := S) h (E.symm k 0) ≤
        ampleBase (S := S) (fun k => mono h (E.symm k)) k := by
      refine Algebra.adjoin_le ?_
      rintro _ ⟨v, rfl⟩
      have : h v / h (E.symm k 0) =
          mono h (Fin.cons v (Fin.tail (E.symm k)) : Fin (j + 1) → Fin (r + 1)) / mono h (E.symm k) := by
        rw [mono_cons, mono_succ h (E.symm k), mul_div_mul_right _ _ hq]
      change h v / h (E.symm k 0) ∈ _
      rw [this]
      exact hgen k _
    have hinv : h (E.symm k 0) ^ (j + 1) / mono h (E.symm k) ∈
        ampleBase (S := S) (fun k => mono h (E.symm k)) k := by
      have : h (E.symm k 0) ^ (j + 1) = mono h (fun _ => E.symm k 0 : Fin (j + 1) → Fin (r + 1)) := by
        simp [mono, Finset.prod_const]
      rw [this]
      exact hgen k _
    have ha' : a = a * (mono h (E.symm k) / h (E.symm k 0) ^ (j + 1)) ^ (∑ I', nI I') *
        (h (E.symm k 0) ^ (j + 1) / mono h (E.symm k)) ^ (∑ I', nI I') := by
      rw [mul_assoc, ← mul_pow, div_mul_div_cancel₀ (pow_ne_zero _ hl),
        div_self (by rw [mono_succ]; exact hk'), one_pow, mul_one]
    rw [ha']
    exact Subalgebra.mul_mem _ (hbase (hv.closed _ hl hb)) (Subalgebra.pow_mem _ hinv _)
  · have hk' : mono h (E.symm k) ≠ 0 := hk
    rw [mono_succ] at hk'
    have hl : h (E.symm k 0) ≠ 0 := left_ne_zero_of_mul hk'
    obtain ⟨n, a, b, J, ha, hb, hsum, hJ⟩ := hv.affine (E.symm k 0) hl
    have hR : ampleRing H 1 (h (E.symm k 0)) ⊆ ampleRing (H.pow (j + 1)) 1 (mono h (E.symm k)) :=
      fun c hc => Set.mem_iInter.mpr fun I => ampleChart_le hH _ I (Set.mem_iInter.mp hc I)
    refine ⟨n, a, b, J, fun i => hR (ha i), fun i => hR (hb i), hsum, fun i I => ?_⟩
    obtain ⟨e, he⟩ := hJ i I
    exact ⟨e, ampleChart_le hH _ I he⟩
end GroundTheory.Heights₂.Heights.Kleiman.VeryAmplePow
