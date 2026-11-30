-- Prove2me | solution 1 for NUS.CompressionState.exists_unitGraph_neighbor_at
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T03:22:05.675491+00:00
-- url     : https://prove2.me/submissions/443d4462-9087-4ef4-b60d-0217290e908d

import Definitions.hex_2f.hex_c3.Def_NUSLean_CollisionLattice
import Definitions.hex_39.hex_42.Def_NUSLean_CleanRectangle
import Definitions.hex_d2.hex_72.Def_NUSLean_CommonCut
import Definitions.hex_f4.hex_bd.Def_NUSLean_Contraction
import Definitions.hex_64.hex_d4.Def_NUSLean_Compression
import Theorems.hex_b1.hex_32.Thm_NUS_CompressionState_unitGraph_adj_of_row
import Theorems.hex_26.hex_98.Thm_NUS_Bernoulli_optionOutcome_none
import Theorems.hex_31.hex_61.Thm_NUS_Bernoulli_optionOutcome_some
import Theorems.hex_75.hex_33.Thm_NUS_Bernoulli_piOptionEquivProd_symm_apply
attribute [local simp] NUS.Bernoulli.optionOutcome_none
attribute [local simp] NUS.Bernoulli.optionOutcome_some
attribute [local simp] NUS.Bernoulli.piOptionEquivProd_symm_apply



set_option autoImplicit false
open NUS
open MinimalNUS
namespace NUS
namespace CompressionState
theorem _root_.solution {p n : ℕ}
    {S : MinimalNUS p n} {P : S.Pairing} {C V : Type*}
    [Fintype C] [DecidableEq C] [Fintype V] [DecidableEq V]
    (st : CompressionState S P C V) {R : ℤ} (r : Fin n → ℤ)
    (hr : r ∈ S.colLat P)
    (hR : (∑ c : C, |st.basis.repr (Submodule.Quotient.mk r) (Sum.inl c)|) ≤ R)
    (i : V)
    (hu : IsUnitRelation
      (fun u => st.basis.repr (Submodule.Quotient.mk r) (Sum.inr u)))
    (hi : st.basis.repr (Submodule.Quotient.mk r) (Sum.inr i) = 1) :
    ∃ y : Option V, (st.unitGraph R).Adj (some i) y := by
  let w : V → ℤ := fun u => st.basis.repr (Submodule.Quotient.mk r) (Sum.inr u)
  change w i = 1 at hi
  rcases hu with ⟨a, ha⟩ | ⟨a, b, hab, ha⟩ | ⟨a, ha⟩ | ⟨a, b, hab, ha⟩
  · have hai : a = i := by
      by_contra h
      have := congrFun ha i
      simp [w, h] at this hi
      omega
    subst a
    exact ⟨none, (st.unitGraph_adj_of_row hr hR (by simp)
      (by simpa [CompressionState.IsEdgeRow, w] using ha)).symm⟩
  · have hai : a = i := by
      by_contra hia
      have hbi : b ≠ i := by
        intro hbi
        subst b
        have hv := congrFun ha i
        simp [w, hia] at hv hi
        omega
      have hv := congrFun ha i
      simp [w, hia, hbi] at hv hi
      omega
    subst a
    exact ⟨some b, st.unitGraph_adj_of_row hr hR (by simp [hab])
      (by simpa [CompressionState.IsEdgeRow, w] using ha)⟩
  · have hv := congrFun ha i
    exfalso
    by_cases hai : a = i <;> simp [w, hai] at hv hi <;> omega
  · have hbi : b = i := by
      by_contra hbi
      have hai : a ≠ i := by
        intro hai
        subst a
        have hv := congrFun ha i
        simp [w, hbi] at hv hi
        omega
      have hv := congrFun ha i
      simp [w, hai, hbi] at hv hi
      omega
    subst b
    exact ⟨some a, st.unitGraph_adj_of_row hr hR
      (by intro e; exact hab (Option.some.inj e).symm)
      (by
        change (fun u => st.basis.repr (Submodule.Quotient.mk r) (Sum.inr u)) =
          Pi.single i 1 - Pi.single a 1
        rw [ha]
        ext u
        simp only [Pi.neg_apply, Pi.sub_apply]
        ring)⟩
end CompressionState
end NUS
