-- Prove2me | solution 1 for TeleportGates.Ck.teleport_n_qubits
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-05T17:24:38.881921+00:00
-- url     : https://prove2.me/submissions/fa281c50-128c-4bd4-abd6-67905e447ab6

import Mathlib
import Definitions.hex_fb.hex_b4.Def_QAlgorithms_Defs_Basic
import Definitions.hex_9d.hex_ea.Def_TeleportGates_Ck_bellVec
import Definitions.hex_71.hex_9d.Def_TeleportGates_Ck_eprState
import Definitions.hex_c4.hex_78.Def_TeleportGates_Ck_teleportOutput
import Definitions.hex_69.hex_8e.Def_TeleportGates_Ck_pauliFrame

open QAlgorithms TeleportGates.Ck

namespace TeleportNQubitsAux

lemma sqrt2_inv_sq : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ = 1 / 2 := by
  rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
  push_cast; ring

lemma one_entry (x z u v : Bool) :
    star (bell1 x z (u, v)) * epr1 (v, v) =
      (1 / 2 : ℂ) * ((if x then pauliX else 1) * (if z then pauliZ else 1)) v u := by
  have h := sqrt2_inv_sq
  cases x <;> cases z <;> cases u <;> cases v <;>
    simp [bell1, epr1, pauliX, pauliZ, Matrix.mul_apply, Matrix.one_apply, Complex.conj_ofReal] <;> linear_combination h

lemma frame_entry (x z v u : Bool) :
    ((if x then pauliX else 1) * (if z then pauliZ else 1)) v u =
      if u = (v ^^ x) then (if z && u then -1 else 1) else 0 := by
  cases x <;> cases z <;> cases u <;> cases v <;>
    simp [pauliX, pauliZ, Matrix.mul_apply, Matrix.one_apply]

lemma pauliFrame_apply (n : ℕ) (x z c a : Qubits n) :
    pauliFrame n x z c a =
      if a = (fun i => c i ^^ x i) then ∏ i, (if z i && a i then (-1 : ℂ) else 1) else 0 := by
  simp only [pauliFrame, Matrix.of_apply, frame_entry]
  split_ifs with h
  · subst h; simp
  · obtain ⟨i, hi⟩ : ∃ i, a i ≠ (c i ^^ x i) := by
      by_contra hne; push Not at hne; exact h (funext hne)
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

lemma act_apply (n : ℕ) (x z : Qubits n) (ψ : EuclideanSpace ℂ (Qubits n)) (c : Qubits n) :
    act (pauliFrame n x z) ψ c =
      (∏ i, (if z i && (c i ^^ x i) then (-1 : ℂ) else 1)) * ψ (fun i => c i ^^ x i) := by
  simp only [act, PiLp.toLp_apply, Matrix.mulVec, dotProduct, pauliFrame_apply, ite_mul, zero_mul]
  rw [Finset.sum_ite_eq' Finset.univ]
  simp

end TeleportNQubitsAux

open TeleportNQubitsAux in
theorem solution (n : ℕ) (ψ : EuclideanSpace ℂ (Qubits n)) (x z : Qubits n) :
    teleportOutput (bellVec n x z) ψ (eprState n) = ((2 : ℂ) ^ n)⁻¹ • act (pauliFrame n x z) ψ ∧
      ‖teleportOutput (bellVec n x z) ψ (eprState n)‖ ^ 2 = ‖ψ‖ ^ 2 / 4 ^ n := by
  have key : teleportOutput (bellVec n x z) ψ (eprState n) =
      ((2 : ℂ) ^ n)⁻¹ • act (pauliFrame n x z) ψ := by
    ext c
    simp only [teleportOutput, PiLp.toLp_apply, PiLp.smul_apply, smul_eq_mul, act,
      Matrix.mulVec, dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_eq_single c]
    · simp only [bellVec, eprState, PiLp.toLp_apply, pauliFrame, Matrix.of_apply, star_prod]
      have : ∀ i, star (bell1 (x i) (z i) (a i, c i)) * epr1 (c i, c i) =
          (1 / 2 : ℂ) * ((if x i then pauliX else 1) * (if z i then pauliZ else 1)) (c i) (a i) :=
        fun i => one_entry _ _ _ _
      calc (∏ i, star (bell1 (x i) (z i) (a i, c i))) * ψ a * ∏ i, epr1 (c i, c i)
          = (∏ i, (star (bell1 (x i) (z i) (a i, c i)) * epr1 (c i, c i))) * ψ a := by
            rw [Finset.prod_mul_distrib]; ring
        _ = _ := by
            simp_rw [this, Finset.prod_mul_distrib]
            simp [Finset.prod_const, Finset.card_univ]; ring
    · intro b _ hb
      obtain ⟨i, hi⟩ : ∃ i, b i ≠ c i := by
        by_contra hne; push Not at hne; exact hb (funext hne)
      have : eprState n (b, c) = 0 := by
        simp only [eprState, PiLp.toLp_apply]
        exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [epr1, hi])
      rw [this, mul_zero]
    · simp
  refine ⟨key, ?_⟩
  rw [key, norm_smul, mul_pow]
  have hn : ‖act (pauliFrame n x z) ψ‖ ^ 2 = ‖ψ‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    simp_rw [act_apply, norm_mul]
    have hs : ∀ c : Qubits n,
        ‖∏ i, (if z i && (c i ^^ x i) then (-1 : ℂ) else 1)‖ = 1 := by
      intro c; rw [norm_prod]; exact Finset.prod_eq_one fun i _ => by split_ifs <;> simp
    simp_rw [hs, one_mul]
    let e : Qubits n ≃ Qubits n :=
      { toFun := fun c i => c i ^^ x i, invFun := fun c i => c i ^^ x i,
        left_inv := fun c => by funext i; simp, right_inv := fun c => by funext i; simp }
    exact Fintype.sum_equiv e _ _ fun c => rfl
  rw [hn, norm_inv, norm_pow]
  simp [div_eq_inv_mul]
  left; rw [← pow_mul, mul_comm, pow_mul]; norm_num
