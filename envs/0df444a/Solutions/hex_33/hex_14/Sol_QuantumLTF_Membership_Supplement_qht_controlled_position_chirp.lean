-- Prove2me | solution 1 for QuantumLTF.Membership.Supplement.qht_controlled_position_chirp
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-06T19:32:48.453003+00:00
-- url     : https://prove2.me/submissions/ad04237e-f649-440f-b2ef-db67a6a51813

import Mathlib
import Definitions.hex_f4.hex_89.Def_Section5Verified_Section5OscillatorFactors
import Theorems.hex_a5.hex_9d.Thm_QuantumLTF_Membership_Supplement_qht_triple_phase_gate

open QAlgorithms QuantumLTF.Membership QuantumLTF.Membership.Supplement QuantumLTF.Example
open Thm49Primitives
set_option autoImplicit false
set_option maxHeartbeats 850000

private theorem phase_add (a b : ℝ) :
    section5_phase a*section5_phase b = section5_phase (a+b) := by
  unfold section5_phase
  rw [← Complex.exp_add]
  push_cast
  congr 1
  ring

private theorem lift_unitary {n m : ℕ} (e : Fin n ↪ Fin m) (f : Circuit gates12 n) :
    Circuit.unitary (f.map (Thm49Primitives.GateApp.mapWires e)) = embedOp f.unitary e := by
  induction f with
  | nil => simp [Circuit.unitary,embedOp_one]
  | cons g f ih =>
    simp only [List.map_cons,circuit_unitary_cons]
    rw [ih,embedOp_mul,embedOp_embedOp]
    rfl

private theorem lift_diagonal {n m : ℕ} (e : Fin n ↪ Fin m) (v : Qubits n → ℂ) :
    embedOp (Matrix.diagonal v) e = Matrix.diagonal (fun y => v (y ∘ e)) := by
  classical
  ext y z
  by_cases h : y = z
  · subst z
    simp [embedOp]
  · have hon (hoff : ∀ i, i ∉ Set.range e → y i = z i) : y ∘ e ≠ z ∘ e := by
      intro he
      apply h
      funext i
      by_cases hi : i ∈ Set.range e
      · obtain ⟨j,rfl⟩ := hi
        exact congrFun he j
      · exact hoff i hi
    rw [Matrix.diagonal_apply_ne _ h]
    unfold embedOp
    simp only [Matrix.of_apply]
    split_ifs with hp
    · exact Matrix.diagonal_apply_ne _ (hon hp)
    · rfl

private theorem one_phase {n : ℕ} (j : Fin n) (t : ℝ) :
    (Circuit.unitary [section5_single_phase_gate j t]) =
      Matrix.diagonal (fun z : Qubits n => section5_phase (if z j then t else 0)) := by
  simp only [circuit_unitary_cons,circuit_unitary_nil,one_mul]
  let e : Fin 1 ↪ Fin n := (section5_single_phase_gate j t).wires
  exact lift_diagonal e (fun z => section5_phase (if z 0 then t else 0))

private theorem two_phase {n : ℕ} (i j : Fin n) (h : i ≠ j) (t : ℝ) :
    (Circuit.unitary [section5_pair_phase_gate i j h t]) =
      Matrix.diagonal (fun z : Qubits n => section5_phase (if z i && z j then t else 0)) := by
  simp only [circuit_unitary_cons,circuit_unitary_nil,one_mul]
  let e : Fin 2 ↪ Fin n := (section5_pair_phase_gate i j h t).wires
  exact lift_diagonal e (fun z => section5_phase (if z 0 && z 1 then t else 0))

private theorem three_phase {n : ℕ} (i j k : Fin n)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (t : ℝ) :
    ∃ c : Circuit gates12 n, c.size ≤ 5 ∧
      c.unitary = Matrix.diagonal (fun z : Qubits n =>
        section5_phase (if z i && z j && z k then t else 0)) := by
  obtain ⟨c,hc,hu⟩ := qht_triple_phase_gate t
  let e : Fin 3 ↪ Fin n := ⟨![i,j,k], by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all [Ne.symm hij,Ne.symm hik,Ne.symm hjk]⟩
  refine ⟨c.map (Thm49Primitives.GateApp.mapWires e),by simpa [Circuit.size] using hc,?_⟩
  rw [lift_unitary,hu,lift_diagonal]
  rfl

private theorem concat_diagonal {ι : Type*} {n : ℕ} (l : List ι)
    (C : ι → Circuit gates12 n) (θ : ι → Qubits n → ℝ) (L : ℕ)
    (hC : ∀ i, (C i).size ≤ L ∧ (C i).unitary = Matrix.diagonal (fun z => section5_phase (θ i z))) :
    (l.flatMap C).length ≤ l.length*L ∧
      (Circuit.unitary (l.flatMap C)) =
        Matrix.diagonal (fun z => section5_phase ((l.map fun i => θ i z).sum)) := by
  induction l with
  | nil =>
    simp [Circuit.unitary,section5_phase,Matrix.diagonal_one]
  | cons i l ih =>
    constructor
    · simpa [Circuit.size,Nat.succ_mul,add_comm] using Nat.add_le_add (hC i).1 ih.1
    · rw [List.flatMap_cons,circuit_unitary_append,ih.2,(hC i).2,Matrix.diagonal_mul_diagonal]
      congr
      funext z
      simp only [Pi.mul_apply,List.map_cons,List.sum_cons,phase_add]
      rw [add_comm]

theorem solution (q : ℕ) (t : ℝ) :
    ∃ c : Circuit gates12 (q+1), c.size ≤ 5*q^2+q+1 ∧
      c.unitary = Matrix.diagonal (fun z : Qubits (q+1) =>
        section5_phase (if z (Fin.last q) then t*(scalarGrid (Fin.init z))^2 else 0)) := by
  classical
  let j₀ := Fin.last q
  let w (i : Fin q) : ℝ := (2:ℝ)^(q-1-i.val)
  let c₀ : ℝ := (↑(2^(q-1) : ℕ):ℝ)
  let s : ℝ := Real.sqrt (4*Real.pi/(2:ℝ)^q)
  let T := t*s^2
  let α (p : Fin q × Fin q) (z : Qubits (q+1)) :=
    if z j₀ && z p.1.castSucc && z p.2.castSucc then T*w p.1*w p.2 else 0
  let β (i : Fin q) (z : Qubits (q+1)) :=
    if z j₀ && z i.castSucc then -2*T*c₀*w i else 0
  let γ (z : Qubits (q+1)) := if z j₀ then T*c₀^2 else 0
  have haz : ∀ i : Fin q, j₀ ≠ i.castSucc := fun i => (Fin.castSucc_ne_last i).symm
  have hα (p : Fin q × Fin q) :
      ∃ c : Circuit gates12 (q+1), c.size ≤ 5 ∧
        c.unitary = Matrix.diagonal (fun z => section5_phase (α p z)) := by
    obtain ⟨i,j⟩ := p
    by_cases h : i = j
    · subst j
      refine ⟨[section5_pair_phase_gate j₀ i.castSucc (haz i) (T*w i*w i)],by norm_num [Circuit.size],?_⟩
      rw [two_phase]
      simp [α, Bool.and_assoc]
    · exact three_phase j₀ i.castSucc j.castSucc (haz i) (haz j)
        (fun H => h (Fin.castSucc_injective q H)) _
  choose A hA using hα
  let B (i : Fin q) : Circuit gates12 (q+1) :=
    [section5_pair_phase_gate j₀ i.castSucc (haz i) (-2*T*c₀*w i)]
  have hB (i : Fin q) : (B i).size ≤ 1 ∧
      (B i).unitary = Matrix.diagonal (fun z => section5_phase (β i z)) :=
    ⟨le_rfl,two_phase _ _ _ _⟩
  let C : Circuit gates12 (q+1) := [section5_single_phase_gate j₀ (T*c₀^2)]
  have hC : C.unitary = Matrix.diagonal (fun z => section5_phase (γ z)) := one_phase _ _
  let a := (Finset.univ : Finset (Fin q × Fin q)).toList
  let b := (Finset.univ : Finset (Fin q)).toList
  obtain ⟨ha,hAu⟩ := concat_diagonal a A α 5 hA
  obtain ⟨hb,hBu⟩ := concat_diagonal b B β 1 hB
  refine ⟨(a.flatMap A ++ b.flatMap B) ++ C,?_,?_⟩
  · simp only [Circuit.size,List.length_append]
    have ha' : (a.flatMap A).length ≤ q^2*5 := by
      simpa [a,Fintype.card_prod,pow_two] using ha
    have hb' : (b.flatMap B).length ≤ q := by simpa [b] using hb
    have hc : C.length = 1 := rfl
    omega
  · rw [circuit_unitary_append,circuit_unitary_append,hAu,hBu,hC,
      Matrix.diagonal_mul_diagonal,Matrix.diagonal_mul_diagonal]
    congr
    funext z
    simp only [Pi.mul_apply,phase_add]
    congr 1
    have ha_sum : (a.map (fun p => α p z)).sum = ∑ p, α p z := by
      simp [a,Finset.sum_toList]
    have hb_sum : (b.map (fun i => β i z)).sum = ∑ i, β i z := by
      simp [b,Finset.sum_toList]
    rw [ha_sum,hb_sum]
    cases hz : z j₀
    · simp [α,β,γ,hz]
    · let u (i : Fin q) := if z i.castSucc then w i else 0
      have hbits : ((bitsValue (Fin.init z) : ℕ):ℝ) = ∑ i, u i := by
        unfold bitsValue
        push_cast
        refine Finset.sum_congr rfl fun i _ => ?_
        change (if z i.castSucc then (2:ℝ)^(q-1-i.val) else 0) = u i
        cases hh : z i.castSucc <;> simp [u,w,hh]
      have hgrid : scalarGrid (Fin.init z) = ((∑ i, u i)-c₀)*s := by
        unfold scalarGrid
        rw [hbits]
      have hαu (p : Fin q × Fin q) : α p z = T*u p.1*u p.2 := by
        unfold α u
        cases h1 : z p.1.castSucc <;> cases h2 : z p.2.castSucc <;> simp [hz,h1,h2]
      have hβu (i : Fin q) : β i z = -2*T*c₀*u i := by
        unfold β u
        cases h1 : z i.castSucc <;> simp [hz,h1]
      simp_rw [hαu,hβu]
      simp only [γ,hz,if_true]
      rw [hgrid,Fintype.sum_prod_type]
      simp_rw [← Finset.mul_sum]
      rw [show (∑ i : Fin q, T*u i*(∑ j, u j)) =
        T*(∑ i, u i)*(∑ j, u j) by
          rw [← Finset.sum_mul,← Finset.mul_sum]]
      unfold T
      ring
