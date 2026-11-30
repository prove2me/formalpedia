-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_detIdeal_le_mul_d27bb24d5555
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T20:42:45.678071+00:00
-- url     : https://prove2.me/submissions/757af488-ce1c-447b-bb6e-b3878b4b0321

import Mathlib
import Definitions.hex_13.hex_9b.Def_GroundTheory_HeightsAndTheta_Heights_ArithDegreeIdeal
import Definitions.hex_3b.hex_7c.Def_GroundTheory_HeightsAndTheta_Heights_ArithDegreeDetIdeal
import Theorems.hex_ec.hex_eb.Thm_P2M_GroundTheory_Heights__Heights_det_mem_detIdeal_f7c7f520f21e

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open NumberField Matrix
noncomputable section
variable {K : Type*} [Field K] [NumberField K]
namespace GroundTheory.Heights₂.Heights
theorem _root_.solution {r : ℕ} (E : Submodule (𝓞 K) (Fin (r + 1) → 𝓞 K)) :
    detIdeal E ≤ E.map (LinearMap.proj 0) * detIdeal (E.comap (consZero r)) := by
  classical
  set π : (Fin (r + 1) → 𝓞 K) →ₗ[𝓞 K] 𝓞 K := LinearMap.proj 0
  set 𝔞 := E.map π
  set E' := E.comap (consZero r)
  let πE : E →ₗ[𝓞 K] 𝔞 := (π ∘ₗ E.subtype).codRestrict 𝔞 (fun x ↦ Submodule.mem_map_of_mem x.2)
  have hπE : Function.Surjective πE := by
    rintro ⟨a, ha⟩
    obtain ⟨w, hw, rfl⟩ := Submodule.mem_map.mp ha
    exact ⟨⟨w, hw⟩, rfl⟩
  obtain ⟨t, ht⟩ := Module.projective_lifting_property πE LinearMap.id hπE
  have htπ : ∀ a : 𝔞, π (t a) = a := fun a ↦ congrArg Subtype.val (LinearMap.congr_fun ht a)
  rw [detIdeal, Ideal.span_le]
  rintro _ ⟨v, hv, rfl⟩
  let a : Fin (r + 1) → 𝔞 := fun i ↦ ⟨π (v i), Submodule.mem_map_of_mem (hv i)⟩
  let w : Fin (r + 1) → Fin (r + 1) → 𝓞 K := fun i ↦ (t (a i) : Fin (r + 1) → 𝓞 K)
  let e : Fin (r + 1) → Fin (r + 1) → 𝓞 K := fun i ↦ v i - w i
  have hw0 : ∀ i, w i 0 = (a i : 𝓞 K) := fun i ↦ htπ (a i)
  have he0 : ∀ i, e i 0 = 0 := fun i ↦ by
    simp only [e, Pi.sub_apply, hw0]
    exact sub_self _
  have he' : ∀ i, Fin.tail (e i) ∈ E' := by
    intro i
    show consZero r (Fin.tail (e i)) ∈ E
    have : consZero r (Fin.tail (e i)) = e i := by
      conv_rhs => rw [← Fin.cons_self_tail (e i), he0]
      rfl
    rw [this]
    exact E.sub_mem (hv i) (t (a i)).2
  have hvew : v = e + w := by
    funext i
    simp [e]
  have hprop : ∀ i j, (a j : 𝓞 K) • w i = (a i : 𝓞 K) • w j := by
    intro i j
    have h1 : (a j : 𝓞 K) • t (a i) = (a i : 𝓞 K) • t (a j) := by
      rw [← map_smul, ← map_smul]
      congr 1
      ext
      simp only [SetLike.val_smul, smul_eq_mul]
      exact mul_comm _ _
    exact congrArg Subtype.val h1
  have hwzero : ∀ j, (a j : 𝓞 K) = 0 → w j = 0 := by
    intro j hj
    have : a j = 0 := Subtype.ext hj
    simp only [w, this, map_zero, ZeroMemClass.coe_zero]
  rw [hvew]
  change (detRowAlternating : (Fin (r + 1) → 𝓞 K) [⋀^Fin (r + 1)]→ₗ[𝓞 K] 𝓞 K) (e + w) ∈ _
  rw [← AlternatingMap.coe_multilinearMap, MultilinearMap.map_add_univ]
  refine Ideal.sum_mem _ fun S _ ↦ ?_
  set R := S.piecewise e w
  change (Matrix.of R).det ∈ _
  have hRS : ∀ k ∈ S, R k = e k := fun k hk ↦ Finset.piecewise_eq_of_mem _ _ _ hk
  have hRT : ∀ k ∉ S, R k = w k := fun k hk ↦ Finset.piecewise_eq_of_notMem _ _ _ hk
  set T := Finset.univ \ S
  have hT : ∀ k, k ∈ T ↔ k ∉ S := fun k ↦ by simp [T]
  by_cases h2 : 1 < T.card
  ·
    obtain ⟨i, hi, j, hj, hij⟩ := Finset.one_lt_card.mp h2
    have hi' := (hT i).mp hi
    have hj' := (hT j).mp hj
    suffices (Matrix.of R).det = 0 by rw [this]; exact Ideal.zero_mem _
    by_cases haj : (a j : 𝓞 K) = 0
    · apply det_eq_zero_of_row_eq_zero j
      intro k
      rw [of_apply, hRT j hj', hwzero j haj]
      rfl
    · have key : (a j : 𝓞 K) * (Matrix.of R).det = 0 := by
        have hRi : (Matrix.of R) i = w i := hRT i hi'
        have e1 : (a j : 𝓞 K) * (Matrix.of R).det =
            (updateRow (Matrix.of R) i ((a j : 𝓞 K) • w i)).det := by
          rw [det_updateRow_smul, ← hRi, updateRow_eq_self]
        rw [e1, hprop i j, det_updateRow_smul]
        refine mul_eq_zero_of_right _ (det_zero_of_row_eq hij ?_)
        rw [updateRow_self, updateRow_ne (Ne.symm hij)]
        exact (hRT j hj').symm
      exact (mul_eq_zero.mp key).resolve_left haj
  · rcases Nat.lt_or_ge T.card 1 with h0 | h1
    ·
      have hTe : T = ∅ := Finset.card_eq_zero.mp (by omega)
      suffices (Matrix.of R).det = 0 by rw [this]; exact Ideal.zero_mem _
      apply det_eq_zero_of_column_eq_zero 0
      intro k
      have hk : k ∈ S := by
        by_contra hk
        have := (hT k).mpr hk
        rw [hTe] at this
        exact Finset.notMem_empty k this
      rw [of_apply, hRS k hk, he0]
    ·
      obtain ⟨j, hTj⟩ := Finset.card_eq_one.mp (by omega : T.card = 1)
      have hjS : j ∉ S := (hT j).mp (by rw [hTj]; exact Finset.mem_singleton_self j)
      have hkS : ∀ k, k ≠ j → k ∈ S := by
        intro k hk
        by_contra hkS
        have := (hT k).mpr hkS
        rw [hTj, Finset.mem_singleton] at this
        exact hk this
      rw [det_succ_column_zero, Finset.sum_eq_single j]
      · rw [of_apply, hRT j hjS, hw0]
        have hsub : (Matrix.of R).submatrix j.succAbove Fin.succ =
            Matrix.of fun k ↦ Fin.tail (e (j.succAbove k)) := by
          ext k l
          simp only [submatrix_apply, of_apply, Fin.tail]
          rw [hRS _ (hkS _ (Fin.succAbove_ne j k))]
        rw [hsub, mul_assoc]
        exact Ideal.mul_mem_left _ _
          (Ideal.mul_mem_mul (a j).2 (det_mem_detIdeal E' _ fun k ↦ he' _))
      · intro k _ hk
        rw [of_apply, hRS k (hkS k hk), he0, mul_zero, zero_mul]
      · intro h
        exact absurd (Finset.mem_univ j) h
end GroundTheory.Heights₂.Heights
