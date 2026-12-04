-- Prove2me | solution 1 for Section5OrientationLayout.canonical_mixed_orientation_output_law
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-03T22:24:27.347817+00:00
-- url     : https://prove2.me/submissions/1095fec8-fd98-49be-994a-3baffe147215

import Mathlib
import Definitions.hex_79.hex_81.Def_Section5Verified_Section5OrientationLayout
import Definitions.hex_f1.hex_a6.Def_Section5Verified_Section5MixedQEXMeasurement
import Definitions.hex_10.hex_19.Def_Section5Verified_Section5OrientationDecision
import Definitions.hex_d1.hex_29.Def_Section5Verified_Section5ThreeQEXMeasurement

import Theorems.hex_7b.hex_4c.Thm_section5_reversible_circuit_permutation
import Theorems.hex_f5.hex_62.Thm_section5_mixed_three_qex_probability
import Theorems.hex_f5.hex_98.Thm_Section5OrientationLayout_canonical_orientation_circuit
set_option autoImplicit false
set_option maxHeartbeats 850000
open QAlgorithms QuantumLTF.Example QuantumLTF.Membership QuantumLTF.Membership.Supplement
open Section5OrientationLayout
open Classical in
theorem solution
    (n q a f : ℕ) (hn : 1 ≤ n) (hgrid : (2:ℝ)^40*(n:ℝ)^2 ≤ (2:ℝ)^q) :
    ∃ c : Circuit gatesRev (width n q a),
      c.size ≤ (128*(n+a+34)^4+1)*3+3+19*(a+2)*n ∧
      ∀ {T : Type} [Fintype T] (x : T → Fin n → Qubits (a+1)) (p : T → ℝ)
        (σ : Matrix (DataWire n a → Bool) (DataWire n a → Bool) ℂ),
        (∀ d, (σ d d).re = ∑ t, if d = estimateBits (x t) then p t else 0) →
        ∀ (w : EuclideanSpace ℝ (Fin n)) (E : EuclideanSpace ℝ (Fin n) → Prop),
          probMixed c.unitary (section5_mixed_qex_density (split n q a) σ w)
            (fun z => E (readout f z)) =
          ∑ t : T, ∑ z : Qubits (n*q) × Qubits (n*q) × Qubits (n*q),
            if E (section5_oriented_direction w (estimateVector f (x t)) z)
              then p t * section5_three_qex_weight n q z else 0 := by
  classical
  obtain ⟨c,hc,hcact⟩ := canonical_orientation_circuit n q a f hn hgrid
  refine ⟨c,hc,?_⟩
  intro T _ x p σ hσ w E
  obtain ⟨F,hF⟩ := section5_reversible_circuit_permutation c
  let I := DataWire n a → Bool
  let J := Qubits (n*q) × Qubits (n*q) × Qubits (n*q)
  let K (z : J) := section5_three_qex_weight n q z
  let A (d : I) (z : J) :=
    E (readout f (F ((split n q a).symm (d,section5_labelled_three_qex_outcome w z))))
  let B (t : T) := estimateBits (x t)
  have hcorrect (t : T) (z : J) :
      A (B t) z ↔ E (section5_oriented_direction w (estimateVector f (x t)) z) := by
    let s := (split n q a).symm (B t,section5_labelled_three_qex_outcome w z)
    obtain ⟨y,hy,hr⟩ := hcact (x t) w z
    have hk : (ket (F s) : EuclideanSpace ℂ (Qubits (width n q a))) = ket y :=
      (hF s).symm.trans hy
    have he : F s = y := by
      by_contra h
      have hh := congrFun (congrArg WithLp.ofLp hk) (F s)
      simp [ket,PiLp.single_apply,h,Ne.symm h] at hh
    change E (readout f (F s)) ↔ _
    rw [he,hr]
  let R (d : I) (z : J) (t : T) : ℝ :=
    if d = B t then (if A (B t) z then p t*K z else 0) else 0
  have hpoint (d : I) (z : J) :
      (if A d z then (σ d d).re*K z else 0) = ∑ t : T, R d z t := by
    rw [hσ]
    by_cases h : A d z
    · rw [if_pos h,Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro t _
      change (if d = B t then p t else 0)*K z = R d z t
      by_cases ht : d = B t
      · subst d
        simp only [R,if_pos rfl,if_pos h,if_true]
      · simp only [R,if_neg ht,zero_mul]
    · rw [if_neg h]
      symm
      apply Finset.sum_eq_zero
      intro t _
      by_cases ht : d = B t
      · subst d
        simp [R,h]
      · simp [R,ht]
  have hsum (t : T) (z : J) : (∑ d : I, R d z t) =
      if E (section5_oriented_direction w (estimateVector f (x t)) z) then p t*K z else 0 := by
    rw [Finset.sum_eq_single (B t)]
    · by_cases h : A (B t) z
      · simp only [R,if_pos rfl,if_pos h,if_pos ((hcorrect t z).mp h)]
      · have he : ¬ E (section5_oriented_direction w (estimateVector f (x t)) z) :=
          fun he => h ((hcorrect t z).mpr he)
        simp only [R,if_pos rfl,if_neg h,if_neg he]
    · intro d _ hd
      simp [R,hd]
    · exact fun h => (h (Finset.mem_univ _)).elim
  calc
    _ = ∑ d : I, ∑ z : J, if A d z then (σ d d).re*K z else 0 :=
      section5_mixed_three_qex_probability (split n q a) σ w c.unitary F hF _
    _ = ∑ d : I, ∑ z : J, ∑ t : T, R d z t := by simp_rw [hpoint]
    _ = ∑ d : I, ∑ t : T, ∑ z : J, R d z t := by
      exact Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
    _ = ∑ t : T, ∑ d : I, ∑ z : J, R d z t := Finset.sum_comm
    _ = ∑ t : T, ∑ z : J, ∑ d : I, R d z t := by
      exact Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
    _ = _ := by
      apply Finset.sum_congr rfl
      intro t _
      apply Finset.sum_congr rfl
      intro z _
      rw [hsum]
