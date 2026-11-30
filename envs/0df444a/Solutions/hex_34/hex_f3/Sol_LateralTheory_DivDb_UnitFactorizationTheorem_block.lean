-- Prove2me | solution 1 for LateralTheory.DivDb.UnitFactorizationTheorem.block
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T19:40:01.976337+00:00
-- url     : https://prove2.me/submissions/0141452a-7a9d-490f-8551-eaf222d7a336

import Definitions.hex_42.hex_24.Def_Development_EtaleCohomology_DivisorCycles_CycleCount
import Definitions.hex_22.hex_a3.Def_Development_EtaleCohomology_DivisorCycles_UnitFactorizationTheorem
import Theorems.hex_e9.hex_99.Thm_LateralTheory_DivDb_UnitFactorizationTheorem_zT_idem
import Theorems.hex_d0.hex_77.Thm_LateralTheory_DivDb_UnitFactorizationTheorem_S_mul
import Theorems.hex_5b.hex_b2.Thm_LateralTheory_DivDb_UnitFactorizationTheorem_Dg_S
import Theorems.hex_4c.hex_cf.Thm_LateralTheory_DivDb_UnitFactorizationTheorem_zT_comm
import Theorems.hex_1f.hex_b9.Thm_LateralTheory_DivDb_UnitFactorizationTheorem_closed_Bk
import Theorems.hex_27.hex_37.Thm_LateralTheory_DivDb_UnitFactorizationTheorem_zT_Bk
import Theorems.hex_dc.hex_4f.Thm_LateralTheory_DivDb_UnitFactorizationTheorem_X_mul
import Theorems.hex_c1.hex_b7.Thm_LateralTheory_DivDb_UnitFactorizationTheorem_X_zero
import Theorems.hex_f7.hex_fb.Thm_LateralTheory_DivDb_UnitFactorizationTheorem_zT_X
import Theorems.hex_c0.hex_e5.Thm_P2M_LateralTheory_DivDb_UnitFactorizationTheorem___mul_f64e4840db09
import Theorems.hex_c1.hex_dd.Thm_LateralTheory_DivDb_UnitFactorizationTheorem_pXp
import Theorems.hex_33.hex_fd.Thm_P2M_LateralTheory_DivDb_UnitFactorizationTheorem___trans_507f1c67b5b0
import Theorems.hex_9e.hex_17.Thm_P2M_LateralTheory_DivDb_UnitFactorizationTheorem___diag_a0283ba90a3e

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open LateralTheory LateralTheory.DivDb LateralTheory.DivDb.UnitFactorizationTheorem
open LateralTheory.DivDb
variable {C : Type} [Field C] {N n : ℕ}
variable {p : Fin n → Mat C N} {A : Subalgebra C (Mat C N)} {E : Fin n → Fin n → Mat C N} {r : Fin n}
namespace LateralTheory.DivDb.UnitFactorizationTheorem
theorem _root_.solution (hp : Sys p) (hE : MUnits A p E) (r : Fin n) {v : Mat C N} (hv : v ∈ A) (hu : IsUnit v) :
    1 - zT p (Bk E r) + zT p (Bk E r) * v ∈ S A p := by
  choose c hc using hE.2.2.2.2.2 v hv
  let M : Matrix {j // j ∈ Bk E r} {j // j ∈ Bk E r} C := fun i j => c i j
  have hcomm := zT_comm hp hE (closed_Bk hE r) hv
  have hXM : X E r M = zT p (Bk E r) * v := by
    have : X E r M = zT p (Bk E r) * v * zT p (Bk E r) := by
      rw [zT_Bk, Finset.sum_mul, Finset.sum_mul]
      simp only [Finset.mul_sum, X]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => (hc i j).symm
    rw [this, mul_assoc, ← hcomm, ← mul_assoc, zT_idem hp]
  have hdet : M.det ≠ 0 := by
    intro h0
    obtain ⟨w, hw0, hw⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
    let M'' : Matrix {j // j ∈ Bk E r} {j // j ∈ Bk E r} C := fun i _ => w i
    have hMM : M * M'' = 0 := by
      ext i j
      rw [Matrix.mul_apply, Matrix.zero_apply]
      exact congrFun hw i
    have h1 : v * X E r M'' = 0 := by
      have h := X_mul hp hE M M''
      rw [hMM, X_zero, hXM] at h
      rw [← zT_X hp hE M'', ← mul_assoc, ← hcomm, h.symm]
    have h2 : X E r M'' = 0 := hu.mul_right_eq_zero.mp h1
    apply hw0
    funext i
    have := pXp hp hE M'' i i
    rw [h2, mul_zero, zero_mul, hE.2.1] at this
    exact (smul_eq_zero.mp this.symm).resolve_right (hp.2 i)
  have hP := Matrix.diagonal_transvection_induction_of_det_ne_zero (fun M => Ψ p E r M ∈ S A p) M hdet
    (fun D hD => by
      show Ψ p E r (Matrix.diagonal D) ∈ S A p
      rw [Ψ_diag hp hE]
      refine Dg_S fun j => ?_
      rw [Matrix.det_diagonal] at hD
      by_cases hj : j ∈ Bk E r
      · simp only [dd, dif_pos hj]; exact Finset.prod_ne_zero_iff.mp hD _ (Finset.mem_univ _)
      · simp [dd, hj])
    (fun t => Ψ_trans hp hE t)
    (fun A' B' _ _ hA hB => by
      show Ψ p E r (A' * B') ∈ S A p
      rw [Ψ_mul hp hE]; exact S_mul hp hA hB)
  have : Ψ p E r M = 1 - zT p (Bk E r) + zT p (Bk E r) * v := by rw [Ψ, hXM]
  rw [← this]; exact hP
end LateralTheory.DivDb.UnitFactorizationTheorem
