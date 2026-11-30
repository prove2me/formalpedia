-- Prove2me | solution 1 for NUS.CompressionState.finish_any
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T04:39:38.788472+00:00
-- url     : https://prove2.me/submissions/23e07892-d263-4bbb-a13f-ab14457d593b

import Definitions.hex_2f.hex_c3.Def_NUSLean_CollisionLattice
import Definitions.hex_39.hex_42.Def_NUSLean_CleanRectangle
import Definitions.hex_d2.hex_72.Def_NUSLean_CommonCut
import Definitions.hex_f4.hex_bd.Def_NUSLean_Contraction
import Definitions.hex_64.hex_d4.Def_NUSLean_Compression
import Theorems.hex_26.hex_98.Thm_NUS_Bernoulli_optionOutcome_none
import Theorems.hex_31.hex_61.Thm_NUS_Bernoulli_optionOutcome_some
import Theorems.hex_75.hex_33.Thm_NUS_Bernoulli_piOptionEquivProd_symm_apply
attribute [local simp] NUS.Bernoulli.optionOutcome_none
attribute [local simp] NUS.Bernoulli.optionOutcome_some
attribute [local simp] NUS.Bernoulli.piOptionEquivProd_symm_apply



set_option autoImplicit false
open NUS
open MinimalNUS
attribute [instance] PackedCompressionState.fintypeC PackedCompressionState.decEqC
  PackedCompressionState.fintypeV PackedCompressionState.decEqV
namespace NUS
namespace CompressionState
theorem _root_.solution {p n E : ℕ} {S : MinimalNUS p n} {P : S.Pairing}
    {C V : Type*} [Fintype C] [DecidableEq C] [Fintype V] [DecidableEq V]
    (st : CompressionState S P C V) {M : ℤ} (hM : st.CoreBound M)
    (hcard : (((Fintype.card C + Fintype.card V : ℕ) : ℝ)) ≤
      E * (Real.sqrt n + n / Real.log p))
    (hnorm : M + 1 ≤ (n : ℤ) ^ E) :
    ∃ (K : ℕ) (Q : Submodule ℤ (Fin n → ℤ)),
      Q ≤ S.colLat P ∧
      (∀ (v : Fin n → ℤ) (c : ℤ), c ≠ 0 → c • v ∈ Q → v ∈ Q) ∧
      Module.finrank ℤ Q = n - K ∧
      ((K : ℝ) ≤ E * (Real.sqrt n + n / Real.log p)) ∧
      ∃ b : Module.Basis (Fin K) ℤ ((Fin n → ℤ) ⧸ Q),
        ∀ i : Fin n,
          ∑ k, |b.repr (Submodule.Quotient.mk (Pi.single i 1)) k| ≤
            (n : ℤ) ^ E := by
  classical
  let b : Module.Basis (Fin (Fintype.card (Sum C V))) ℤ ((Fin n → ℤ) ⧸ st.Q) :=
    st.basis.reindex (Fintype.equivFin (Sum C V))
  refine ⟨Fintype.card (Sum C V), st.Q, st.le_colLat, st.primitive, ?_, ?_, b, ?_⟩
  · have hr := st.Q.finrank_quotient_add_finrank
    have hq : Module.finrank ℤ ((Fin n → ℤ) ⧸ st.Q) = Fintype.card (Sum C V) := by
      simpa using Module.finrank_eq_card_basis st.basis
    have ha : Module.finrank ℤ (Fin n → ℤ) = n := by
      simp
    have hr' : Fintype.card (Sum C V) + Module.finrank ℤ st.Q = n := by
      calc
        Fintype.card (Sum C V) + Module.finrank ℤ st.Q =
            Module.finrank ℤ ((Fin n → ℤ) ⧸ st.Q) + Module.finrank ℤ st.Q := by rw [hq]
        _ = Module.finrank ℤ (Fin n → ℤ) := hr
        _ = n := ha
    omega
  · simpa using hcard
  · intro i
    have hlive : (∑ v : V,
        |st.basis.repr (Submodule.Quotient.mk (Pi.single i 1)) (Sum.inr v)|) ≤ 1 := by
      rcases howner : st.blocks.owner i with _ | w
      · simp_rw [st.live_coord]
        simp [howner]
      · rw [Finset.sum_eq_single w]
        · rw [st.live_coord]
          simp [howner]
        · intro v hv hvw
          rw [st.live_coord]
          simp [howner, Ne.symm hvw]
        · simp
    calc
      ∑ k, |b.repr (Submodule.Quotient.mk (Pi.single i 1)) k| =
          ∑ q : Sum C V,
            |st.basis.repr (Submodule.Quotient.mk (Pi.single i 1)) q| := by
              simp only [b, Module.Basis.repr_reindex_apply]
              rw [← (Fintype.equivFin (Sum C V)).sum_comp]
              simp
      _ = (∑ c : C,
            |st.basis.repr (Submodule.Quotient.mk (Pi.single i 1)) (Sum.inl c)|) +
          ∑ v : V,
            |st.basis.repr (Submodule.Quotient.mk (Pi.single i 1)) (Sum.inr v)| := by
              rw [Fintype.sum_sum_type]
      _ ≤ M + 1 := add_le_add (hM i) hlive
      _ ≤ (n : ℤ) ^ E := hnorm
end CompressionState
end NUS
