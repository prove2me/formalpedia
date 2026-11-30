-- Prove2me | solution 1 for PositivityTheory.Xgn.t_dotdual_bc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T13:32:08.949657+00:00
-- url     : https://prove2.me/submissions/b08d3d55-9721-4ad3-9004-95f55ca8f120

import Mathlib
import Definitions.hex_4b.hex_5f.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_LieLatticeData
import Definitions.hex_b2.hex_f1.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_AffineHilbertIdealSheafOfQuotientIdealTop
import Definitions.hex_3b.hex_ef.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_LocallyFreeFiniteProjectiveBaseChange
import Definitions.hex_53.hex_67.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_XDotdualBc
import Theorems.hex_01.hex_d9.Thm_PositivityTheory_Xgn_A_dotdual_bc_mem_dotDual
import Theorems.hex_18.hex_75.Thm_PositivityTheory_Xgn_A_dotdual_bc_dot_bij
import Theorems.hex_f6.hex_78.Thm_PositivityTheory_Xgn_A_dotdual_bc_exists_system
import Theorems.hex_55.hex_67.Thm_PositivityTheory_Xgn_A_dotdual_bc_bc_dot
import Theorems.hex_c0.hex_ba.Thm_GlobalTheory_CompanionTheory_Ar_Num_DualLattice_locFree_dual


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.CompanionTheory.Ar.Num
open PositivityTheory.Xgn.A_dotdual_bc
namespace PositivityTheory.Xgn
theorem _root_.solution : ∀ {o Ω C : Type} [CommRing o] [Field Ω] [Field C] [Algebra o Ω] [Algebra o C] [Algebra Ω C] [IsScalarTower o Ω C] (R : Subalgebra o Ω) (RC : Subalgebra o C), (∀ a ∈ R, algebraMap Ω C a ∈ RC) → ∀ (m : ℕ) (L : AddSubgroup (Fin m → Ω)), LocFree R m L → LocFree R m (dotDual R L) ∧ dotDual R (dotDual R L) = L ∧ dotDual RC (spanOver RC (bcMap Ω C (Fin m) '' L)) = spanOver RC (bcMap Ω C (Fin m) '' (dotDual R L : AddSubgroup (Fin m → Ω))) := by
  intro o Ω C _ _ _ _ _ _ _ R RC hR m L h
  obtain ⟨h1, h2⟩ := DualLattice.locFree_dual R (dotProductBilin Ω Ω (m := Fin m) (A := Ω))
    (dot_bij m) m L (dotDual R L) h (fun w => mem_dotDual R L w)
  refine ⟨h1, ?_, ?_⟩
  · ext v
    rw [mem_dotDual, h2]
    refine forall₂_congr fun w _ => ?_
    rw [dotProduct_comm]
    rfl
  obtain ⟨k, v, l, hv, hl, hs⟩ := exists_system R L h
  apply le_antisymm
  · intro u hu
    rw [mem_dotDual] at hu
    have key : u = ∑ i, (bcMap Ω C (Fin m) (v i) ⬝ᵥ u) • bcMap Ω C (Fin m) (l i) := by
      funext j
      have h3 : ∀ j', ∑ i, algebraMap Ω C (l i j) * algebraMap Ω C (v i j')
          = if j' = j then 1 else 0 := fun j' => by
        have := congrArg (algebraMap Ω C) (hs j j')
        rw [map_sum] at this
        simp only [map_mul] at this
        rw [this]
        split_ifs <;> simp
      have h4 : ∀ (x : Fin m → Ω) j, bcMap Ω C (Fin m) x j = algebraMap Ω C (x j) := fun _ _ => rfl
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, dotProduct, h4, Finset.sum_mul]
      rw [Finset.sum_comm]
      calc u j = ∑ j', (if j' = j then 1 else 0) * u j' := by simp
        _ = _ := Finset.sum_congr rfl fun j' _ => by
          rw [← h3, Finset.sum_mul]
          exact Finset.sum_congr rfl fun i _ => by ring
    rw [key]
    refine AddSubgroup.sum_mem _ fun i _ => AddSubgroup.subset_closure ?_
    refine ⟨_, hu _ (AddSubgroup.subset_closure ⟨1, RC.one_mem, _, ⟨v i, hv i, rfl⟩, ?_⟩), _,
      ⟨l i, hl i, rfl⟩, rfl⟩
    rw [one_smul]
  · refine (AddSubgroup.closure_le _).2 ?_
    rintro _ ⟨a, ha, _, ⟨w, hw, rfl⟩, rfl⟩
    refine (mem_dotDual _ _ _).2 fun x hx => ?_
    induction hx using AddSubgroup.closure_induction with
    | mem x hx =>
      obtain ⟨b, hb, _, ⟨e, he, rfl⟩, rfl⟩ := hx
      rw [smul_dotProduct, dotProduct_smul, bc_dot, smul_eq_mul, smul_eq_mul]
      exact RC.mul_mem hb (RC.mul_mem ha (hR _ ((mem_dotDual R L w).1 hw e he)))
    | zero => rw [zero_dotProduct]; exact RC.zero_mem
    | add x y _ _ hx hy => rw [add_dotProduct]; exact RC.add_mem hx hy
    | neg x _ hx => rw [neg_dotProduct]; exact RC.neg_mem hx
end PositivityTheory.Xgn
