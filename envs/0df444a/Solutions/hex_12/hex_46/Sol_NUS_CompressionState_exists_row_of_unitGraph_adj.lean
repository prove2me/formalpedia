-- Prove2me | solution 1 for NUS.CompressionState.exists_row_of_unitGraph_adj
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T04:37:02.95566+00:00
-- url     : https://prove2.me/submissions/bdd88dc4-b1be-433a-8245-26d5198d5c60

import Definitions.hex_2f.hex_c3.Def_NUSLean_CollisionLattice
import Definitions.hex_39.hex_42.Def_NUSLean_CleanRectangle
import Definitions.hex_d2.hex_72.Def_NUSLean_CommonCut
import Definitions.hex_f4.hex_bd.Def_NUSLean_Contraction
import Definitions.hex_64.hex_d4.Def_NUSLean_Compression
import Theorems.hex_55.hex_9a.Thm_NUS_CompressionState_isEdgeRow_symm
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
    (st : CompressionState S P C V) {R : ℤ} {x y : Option V}
    (hxy : (st.unitGraph R).Adj x y) :
    ∃ r : Fin n → ℤ, r ∈ S.colLat P ∧
      (∑ c : C, |st.basis.repr (Submodule.Quotient.mk r) (Sum.inl c)|) ≤ R ∧
      st.IsEdgeRow r x y := by
  rw [CompressionState.unitGraph, SimpleGraph.fromRel_adj] at hxy
  rcases hxy.2 with ⟨r, hr, hR, he⟩ | ⟨r, hr, hR, he⟩
  · exact ⟨r, hr, hR, he⟩
  · refine ⟨-r, (S.colLat P).neg_mem hr, ?_, st.isEdgeRow_symm r y x he⟩
    simpa only [Submodule.Quotient.mk_neg, map_neg, Finsupp.neg_apply, abs_neg] using hR
end CompressionState
end NUS
