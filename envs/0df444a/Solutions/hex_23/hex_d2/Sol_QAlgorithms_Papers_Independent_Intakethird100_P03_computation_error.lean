-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Intakethird100.P03.computation_error
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-02T16:40:31.600306+00:00
-- url     : https://prove2.me/submissions/3e7328ce-9972-42a3-a910-1fd84ec3ebc5

import Definitions.hex_59.hex_a7.Def_QAlgorithms_Papers_Independent_Intakethird100_P03
import Theorems.hex_d6.hex_4b.Thm_QAlgorithms_Papers_Independent_Intakethird100_P03_operator_errors_add
import Theorems.hex_e5.hex_b2.Thm_QAlgorithms_Nannicini_tvDist_le_of_norm_sub_le
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Group.Submonoid.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option autoImplicit false
noncomputable section
open scoped Matrix.Norms.L2Operator
open QAlgorithms QAlgorithms.Papers.Independent.Intakethird100.P03

private theorem orderedProd_mem_unitary {I : Type*} [Fintype I] [DecidableEq I]
    {L : ℕ} (U : Fin L → Matrix I I ℂ)
    (hU : ∀ j, U j ∈ Matrix.unitaryGroup I ℂ) :
    orderedProd U ∈ Matrix.unitaryGroup I ℂ := by
  apply (Matrix.unitaryGroup I ℂ).list_prod_mem
  intro A hA
  rw [List.mem_reverse, List.mem_ofFn] at hA
  obtain ⟨j, rfl⟩ := hA
  exact hU j

private theorem act_isState {I : Type*} [Fintype I] [DecidableEq I]
    (A : Matrix I I ℂ) (hA : A ∈ Matrix.unitaryGroup I ℂ)
    (v : EuclideanSpace ℂ I) (hv : IsState v) : IsState (act A v) := by
  have hmap : Matrix.toEuclideanCLM (𝕜 := ℂ) (n := I) A ∈ unitary (EuclideanSpace ℂ I →L[ℂ] EuclideanSpace ℂ I) := by
    constructor
    · rw [← map_star, ← map_mul, Unitary.star_mul_self_of_mem hA, map_one]
    · rw [← map_star, ← map_mul, Unitary.mul_star_self_of_mem hA, map_one]
  change ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (n := I) A v‖ = 1
  rw [ContinuousLinearMap.norm_map_of_mem_unitary hmap]
  exact hv

private theorem act_sub_le {I : Type*} [Fintype I] [DecidableEq I]
    (A B : Matrix I I ℂ) (v : EuclideanSpace ℂ I) (hv : IsState v) :
    ‖act A v - act B v‖ ≤ specNorm (A-B) := by
  have hb := (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := I) (A-B)).le_opNorm v
  have heq : Matrix.toEuclideanCLM (𝕜 := ℂ) (n := I) (A-B) v = act A v - act B v := by
    rw [map_sub, ContinuousLinearMap.sub_apply]
    rfl
  rw [heq, hv, mul_one] at hb
  exact hb

private theorem event_sub_le {I : Type*} [Fintype I] [DecidableEq I]
    (v w : EuclideanSpace ℂ I) (P : I → Prop) [DecidablePred P] :
    probEvent v P - probEvent w P ≤ 2 * tvDist (prob v) (prob w) := by
  unfold probEvent tvDist
  rw [← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ i ∈ Finset.univ.filter P, |prob v i - prob w i| :=
      Finset.sum_le_sum fun i hi => le_abs_self _
    _ ≤ ∑ i, |prob v i - prob w i| :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun i hi hni => abs_nonneg _)
    _ = 2 * (2⁻¹ * ∑ i, |prob v i - prob w i|) := by ring

theorem solution {n m w L : ℕ}
    (U V : Fin L → Matrix (Qubits (n + w)) (Qubits (n + w)) ℂ)
    (out : Fin m ↪ Fin (n + w)) (N : Set (Qubits n)) (F : Qubits n → Qubits m)
    (epsilon delta : ℝ) (he : 0 ≤ epsilon) (hehalf : epsilon < 1 / 2) (hd : 0 ≤ delta)
    (hU : ∀ j, U j ∈ Matrix.unitaryGroup (Qubits (n + w)) ℂ)
    (hV : ∀ j, V j ∈ Matrix.unitaryGroup (Qubits (n + w)) ℂ)
    (herror : Computes (orderedProd U) out N F epsilon)
    (happrox : ∀ j, specNorm (V j - U j) ≤ delta) :
    Computes (orderedProd V) out N F (epsilon + 2 * (L : ℝ) * delta) := by
  classical
  have hp := QAlgorithms.Papers.Independent.Intakethird100.P03.operator_errors_add L U V (fun _ => delta) hU hV (fun _ => hd) happrox
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hp
  intro x hx
  have hin : IsState (inputState x w) := by simp [IsState, inputState, ket]
  have hv := act_isState _ (orderedProd_mem_unitary V hV) _ hin
  have hu := act_isState _ (orderedProd_mem_unitary U hU) _ hin
  have hdist := (act_sub_le (orderedProd V) (orderedProd U) (inputState x w) hin).trans hp
  have ht := QAlgorithms.Nannicini.tvDist_le_of_norm_sub_le (n+w) _ _ hv hu (L*delta) hdist
  have hevent := event_sub_le (act (orderedProd U) (inputState x w))
    (act (orderedProd V) (inputState x w)) (fun z => z ∘ out = F x)
  have hsym : tvDist (prob (act (orderedProd U) (inputState x w)))
      (prob (act (orderedProd V) (inputState x w))) =
      tvDist (prob (act (orderedProd V) (inputState x w)))
      (prob (act (orderedProd U) (inputState x w))) := by
    unfold tvDist
    congr 1
    apply Finset.sum_congr rfl
    intro z hz
    exact abs_sub_comm _ _
  rw [hsym] at hevent
  have hold := herror x hx
  linarith
