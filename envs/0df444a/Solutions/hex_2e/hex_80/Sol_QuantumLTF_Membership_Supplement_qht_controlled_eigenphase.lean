-- Prove2me | solution 1 for QuantumLTF.Membership.Supplement.qht_controlled_eigenphase
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-06T21:34:58.24343+00:00
-- url     : https://prove2.me/submissions/ebaedb30-b015-40f9-8c9d-856168430949

import Mathlib
import Definitions.hex_f4.hex_89.Def_Section5Verified_Section5OscillatorFactors
import Theorems.hex_6a.hex_b4.Thm_section5_oscillator_factor_circuit
import Theorems.hex_4d.hex_45.Thm_QuantumLTF_Membership_Supplement_qht_controlled_oscillator_chirp
import Theorems.hex_af.hex_96.Thm_QuantumLTF_Membership_Supplement_qht_discrete_chirp_eigenphase
import Theorems.hex_f1.hex_b7.Thm_SolQFTCircuitExact_embedOp_diagonal
import Theorems.hex_33.hex_14.Thm_QuantumLTF_Membership_Supplement_qht_controlled_position_chirp

open QAlgorithms QuantumLTF.Membership QuantumLTF.Membership.Supplement QuantumLTF.Example
open Thm49Primitives
set_option autoImplicit false
set_option maxHeartbeats 850000

private def splitLast (q : ℕ) : Qubits (q+1) ≃ Qubits q × Bool where
  toFun z := (Fin.init z,z (Fin.last q))
  invFun v := Fin.snoc (α := fun _ => Bool) v.1 v.2
  left_inv z := Fin.snoc_init_self z
  right_inv v := by
    rcases v with ⟨z,b⟩
    simp

private def asBlocks {q : ℕ} (a : Bool → Matrix (Qubits q) (Qubits q) ℂ) :
    Matrix (Qubits (q+1)) (Qubits (q+1)) ℂ :=
  (Matrix.blockDiagonal a).submatrix (splitLast q) (splitLast q)

private theorem block_mul {q : ℕ} (a b : Bool → Matrix (Qubits q) (Qubits q) ℂ) :
    asBlocks a * asBlocks b = asBlocks (fun x => a x*b x) := by
  unfold asBlocks
  rw [Matrix.submatrix_mul_equiv _ _ _ (splitLast q) _,← Matrix.blockDiagonal_mul]

private theorem control_position (q : ℕ) (t : ℝ) :
    Matrix.diagonal (fun z : Qubits (q+1) =>
        section5_phase (if z (Fin.last q) then t*(scalarGrid (Fin.init z))^2 else 0)) =
    asBlocks (fun i => if i then section5_position_chirp q t else 1) := by
  classical
  ext y z
  change Matrix.diagonal _ y z =
    (if y (Fin.last q) = z (Fin.last q) then
      (if y (Fin.last q) then section5_position_chirp q t else 1) (Fin.init y) (Fin.init z)
    else 0)
  by_cases h : y = z
  · subst z
    cases hp : y (Fin.last q) <;> simp [hp,section5_position_chirp,section5_phase]
  · have H (hs : y (Fin.last q) = z (Fin.last q)) : Fin.init y ≠ Fin.init z := by
      intro hi
      apply h
      exact (splitLast q).injective (Prod.ext hi hs)
    rw [Matrix.diagonal_apply_ne _ h]
    by_cases hs : y (Fin.last q) = z (Fin.last q)
    · cases hp : y (Fin.last q) <;>
        simp [hs,hp,section5_position_chirp,Matrix.diagonal_apply_ne _ (H hs),
          Matrix.one_apply_ne (H hs)]
    · simp [hs]

private theorem phase_add (a b : ℝ) :
    section5_phase a*section5_phase b = section5_phase (a+b) := by
  unfold section5_phase
  rw [← Complex.exp_add]
  push_cast
  congr 1
  ring

private theorem phase_norm (a : ℝ) : ‖section5_phase a‖ = 1 := by
  simp [section5_phase,Complex.norm_exp,Complex.mul_re]

private theorem act_scale {n : ℕ} (a : ℂ) (A : Matrix (Qubits n) (Qubits n) ℂ)
    (u : EuclideanSpace ℂ (Qubits n)) :
    act (a • A) u = a • act A u := by
  ext i
  simp [act,Matrix.smul_mulVec]

private theorem correct_phase (q : ℕ) (u : ℝ) :
    Circuit.unitary [section5_single_phase_gate (Fin.last q) u] =
      asBlocks (fun x => if x then
        section5_phase u • (1 : Matrix (Qubits q) (Qubits q) ℂ) else 1) := by
  classical
  simp only [circuit_unitary_cons,circuit_unitary_nil,one_mul]
  let e : Fin 1 ↪ Fin (q+1) := (section5_single_phase_gate (Fin.last q) u).wires
  have E := SolQFTCircuitExact.embedOp_diagonal
    (fun z : Qubits 1 => section5_phase (if z 0 then u else 0)) e
  have E' : embedOp (Matrix.diagonal
      (fun z : Qubits 1 => section5_phase (if z 0 then u else 0))) e =
      Matrix.diagonal (fun z : Qubits (q+1) => section5_phase (if z (Fin.last q) then u else 0)) := E
  change embedOp (Matrix.diagonal (fun z : Qubits 1 =>
    section5_phase (if z 0 then u else 0))) e = _
  rw [E']
  ext y z
  change Matrix.diagonal (fun z : Qubits (q+1) => section5_phase
      (if z (Fin.last q) then u else 0)) y z =
    if y (Fin.last q) = z (Fin.last q) then
      (if y (Fin.last q) then section5_phase u • (1 : Matrix (Qubits q) (Qubits q) ℂ)
        else 1) (Fin.init y) (Fin.init z)
    else 0
  by_cases hy : y = z
  · subst z
    cases b : y (Fin.last q) <;> simp [b,section5_phase]
  · have H (hs : y (Fin.last q) = z (Fin.last q)) : Fin.init y ≠ Fin.init z := by
      intro hi
      apply hy
      exact (splitLast q).injective (Prod.ext hi hs)
    rw [Matrix.diagonal_apply_ne _ hy]
    by_cases hs : y (Fin.last q) = z (Fin.last q)
    · rw [if_pos hs]
      cases b : y (Fin.last q) <;> simp [b,Matrix.one_apply_ne (H hs)]
    · simp [hs]

theorem solution :
    ∃ B c : ℝ, 0 < B ∧ 0 < c ∧
      ∀ q : ℕ, 0 < q → ∀ t : ℝ, 0 ≤ t → t ≤ Real.pi →
        ∃ (V : Matrix (Qubits q) (Qubits q) ℂ) (C : Circuit gates12 (q+1)),
          C.size ≤ 38*q^2+22*q+15 ∧
          (∀ y z : Qubits (q+1),
            C.unitary y z = if y (Fin.last q) = z (Fin.last q) then
              if y (Fin.last q) then V (Fin.init y) (Fin.init z)
              else (1 : Matrix (Qubits q) (Qubits q) ℂ) (Fin.init y) (Fin.init z)
            else 0) ∧
          ∀ k : ℕ, (k:ℝ) ≤ ((2:ℝ)^q)^(4/9:ℝ) →
            ‖act V (discreteHermiteKet q k) -
              section5_phase (-(k:ℝ)*t) • discreteHermiteKet q k‖ ≤
                B*Real.exp (-c*(2:ℝ)^q) := by
  obtain ⟨B,c,hB,hc,happrox⟩ := qht_discrete_chirp_eigenphase
  refine ⟨2*B,c,by positivity,hc,?_⟩
  intro q hq t ht htπ
  let r := if t ≤ Real.pi/2 then t else t/2
  have hr : |r| ≤ Real.pi/2 := by
    unfold r
    split_ifs with h
    · simpa [abs_of_nonneg ht] using h
    · rw [abs_of_nonneg (by positivity)]
      linarith
  let a := -(Real.tan (r/2))/4
  let b := -(Real.sin r)/4
  let U := section5_oscillator_chirps q a b
  obtain ⟨G,hG,hGu⟩ := qht_controlled_oscillator_chirp q hq a b
  have hGu' : G.unitary = asBlocks (fun w => if w then U else 1) := by
    ext y z
    rw [hGu]
    unfold asBlocks
    rw [Matrix.submatrix_apply,Matrix.blockDiagonal_apply]
    change _ = (if y (Fin.last q) = z (Fin.last q) then
      (if y (Fin.last q) then U else 1) (Fin.init y) (Fin.init z) else 0)
    by_cases h : y (Fin.last q) = z (Fin.last q)
    · rw [if_pos h,if_pos h]
      cases y (Fin.last q) <;> rfl
    · rw [if_neg h,if_neg h]
  let W := if t ≤ Real.pi/2 then U else U*U
  let G' : Circuit gates12 (q+1) := if t ≤ Real.pi/2 then G else G++G
  have hG'u : G'.unitary = asBlocks (fun w => if w then W else 1) := by
    dsimp [G',W]
    split_ifs with h
    · exact hGu'
    · rw [circuit_unitary_append G G,hGu',block_mul]
      congr
      funext w
      cases w <;> simp
  have hG's : G'.size ≤ 38*q^2+22*q+14 := by
    unfold G'
    split_ifs <;> simp only [Circuit.size,List.length_append] at * <;> omega
  let P : Circuit gates12 (q+1) := [section5_single_phase_gate (Fin.last q) (t/2)]
  let V := section5_phase (t/2) • W
  let C := G' ++ P
  refine ⟨V,C,?_,?_,?_⟩
  · simp only [C,Circuit.size,List.length_append]
    have hP : P.length = 1 := rfl
    rw [hP]
    exact Nat.add_le_add_right hG's 1
  · have H : C.unitary = asBlocks (fun w => if w then V else 1) := by
      change Circuit.unitary (G'++P) = _
      rw [circuit_unitary_append G' P,show P.unitary = _ from correct_phase q (t/2),hG'u,block_mul]
      congr
      funext w
      cases w <;> simp [V,Matrix.smul_mul]
    rw [H]
    intro y z
    unfold asBlocks
    rw [Matrix.submatrix_apply,Matrix.blockDiagonal_apply]
    change (if y (Fin.last q) = z (Fin.last q) then
      (if y (Fin.last q) then V else 1) (Fin.init y) (Fin.init z) else 0) = _
    by_cases h : y (Fin.last q) = z (Fin.last q)
    · rw [if_pos h,if_pos h]
      cases y (Fin.last q) <;> rfl
    · rw [if_neg h,if_neg h]
  · intro k hk
    let ψ := discreteHermiteKet q k
    let phaseR := section5_phase (-((k:ℝ)+1/2)*r)
    let e := B*Real.exp (-c*(2:ℝ)^q)
    have hA : ‖act U ψ - phaseR • ψ‖ ≤ e := happrox q k hq hk r hr
    have hu : U ∈ Matrix.unitaryGroup (Qubits q) ℂ := by
      obtain ⟨F,_,hF⟩ := section5_oscillator_factor_circuit q hq a b
      change section5_oscillator_chirps q a b ∈ _
      rw [← hF]
      exact circuit_unitary_mem_unitaryGroup F
    have hn : ‖phaseR‖ = 1 := phase_norm _
    have h2 : ‖act (U*U) ψ - (phaseR*phaseR) • ψ‖ ≤ 2*e := by
      rw [act_mul,← smul_smul]
      calc
        _ ≤ ‖act U (act U ψ) - act U (phaseR • ψ)‖ +
            ‖act U (phaseR • ψ) - phaseR • (phaseR • ψ)‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ ≤ e+e := by
          rw [← act_sub, act_norm_of_mem_unitaryGroup hu, act_smul,← smul_sub,norm_smul,hn,one_mul]
          exact add_le_add hA hA
        _ = _ := by ring
    have hW : ‖act W ψ-section5_phase (-((k:ℝ)+1/2)*t) • ψ‖ ≤ 2*e := by
      unfold W
      by_cases h : t ≤ Real.pi/2
      · have ht' : r = t := if_pos h
        rw [if_pos h,← ht']
        exact hA.trans (by linarith [show 0 ≤ e by dsimp [e]; positivity])
      · rw [if_neg h]
        have hrr : r = t/2 := if_neg h
        have hphase : phaseR*phaseR = section5_phase (-((k:ℝ)+1/2)*t) := by
          unfold phaseR
          rw [phase_add,hrr]
          congr 1
          ring
        rw [← hphase]
        exact h2
    have hphase : section5_phase (t/2)*section5_phase (-((k:ℝ)+1/2)*t) =
        section5_phase (-(k:ℝ)*t) := by rw [phase_add]; congr 1; ring
    change ‖act (section5_phase (t/2) • W) ψ-section5_phase (-(k:ℝ)*t) • ψ‖ ≤ _
    rw [act_scale,← hphase,← smul_smul,← smul_sub,norm_smul,phase_norm,one_mul]
    exact hW.trans_eq (by dsimp [e]; ring)
