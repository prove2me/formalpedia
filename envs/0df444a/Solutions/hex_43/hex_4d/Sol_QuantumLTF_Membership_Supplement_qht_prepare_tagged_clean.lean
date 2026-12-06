-- Prove2me | solution 1 for QuantumLTF.Membership.Supplement.qht_prepare_tagged_clean
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-05T21:35:52.40224+00:00
-- url     : https://prove2.me/submissions/d83b9a54-7765-415c-a179-1d7b1de1ef89
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_dc.hex_78.Def_QAlgorithms_Defs_Circuit
import Definitions.hex_5b.hex_97.Def_QuantumLTF_Membership_gates12
import Definitions.hex_85.hex_7d.Def_QuantumLTF_Membership_Uncontrolled
import Definitions.hex_73.hex_74.Def_QuantumLTF_Example_qex
import Definitions.hex_97.hex_23.Def_QuantumLTF_Membership_Supplement_ForwardOnly
import Definitions.hex_94.hex_db.Def_QuantumLTF_Membership_Supplement_projDist

import Definitions.hex_b9.hex_72.Def_Section5Verified_Section5DiscretizationLemma


import Definitions.hex_62.hex_f1.Def_QuantumLTF_Example_HermiteModel
import Definitions.hex_ae.hex_fb.Def_QAlgorithms_Defs_Classical
import Definitions.hex_28.hex_af.Def_QuantumLTF_Membership_Supplement_thm49_primitives
import Theorems.hex_d1.hex_d7.Thm_QuantumLTF_Membership_Supplement_qht_prepare_tagged_basis

open QAlgorithms QuantumLTF.Membership QuantumLTF.Example QuantumLTF.Membership.Supplement Classical
open Thm49Primitives
set_option autoImplicit false
set_option maxHeartbeats 850000

private theorem disjoint_coordinate_norm_sq
    {I J : Type} [Fintype I] [Fintype J] (v : I → EuclideanSpace ℂ J)
    (h : ∀ i j z, v i z ≠ 0 → v j z ≠ 0 → i = j) :
    ‖∑ i, v i‖^2 = ∑ i, ‖v i‖^2 := by
  classical
  have heval (s : Finset I) (z : J) : (∑ i ∈ s, v i) z = ∑ i ∈ s, v i z := by
    induction s using Finset.induction_on with
    | empty => rfl
    | insert i s hi ih => simp only [Finset.sum_insert hi, PiLp.add_apply, ih]
  have hpoint (z : J) : ‖∑ i, v i z‖^2 = ∑ i, ‖v i z‖^2 := by
    by_cases hz : ∃ i, v i z ≠ 0
    · obtain ⟨i,hi⟩ := hz
      have hy (j : I) (hj : j ≠ i) : v j z = 0 :=
        not_ne_iff.mp (fun hnonzero => hj (h j i z hnonzero hi))
      have hs : (∑ j, v j z) = v i z := by
        apply Finset.sum_eq_single i
        · intro j _ hj
          exact hy j hj
        · simp
      have hn : (∑ j, ‖v j z‖^2) = ‖v i z‖^2 := by
        apply Finset.sum_eq_single i
        · intro j _ hj
          simp [hy j hj]
        · simp
      rw [hs, hn]
    · have hzero (i : I) : v i z = 0 := not_ne_iff.mp (fun hne => hz ⟨i,hne⟩)
      simp [hzero]
  simp_rw [EuclideanSpace.norm_sq_eq, heval, hpoint]
  exact Finset.sum_comm

theorem solution :
    ∃ Cg Cs : ℝ, 0 < Cg ∧ 0 < Cs ∧
      ∀ D q : ℕ, 2 ≤ D → D ≤ 2^q →
      ∀ δ : ℝ, 0 < δ → δ < 1/2 → Real.log (1/δ) < D →
        Cg*(D:ℝ)^(9/4:ℝ)*(1/δ)^(13/4:ℝ) ≤ (2:ℝ)^q →
        ∃ a₀ : ℕ, ∀ a : ℕ, a₀ ≤ a → ∃ P : Circuit gates12 (q+(q+a)),
          (P.size : ℝ) ≤ Cs*Real.log ((2:ℝ)^q)^3*Real.log (1/δ) ∧
          ∀ c : Fin D → ℂ, (∑ k, ‖c k‖^2) = 1 →
            let input := ∑ k : Fin D, c k •
              ket (Fin.append (natToBits q k) (fun _ : Fin (q+a) => false))
            let tagged := ∑ k : Fin D, c k • (WithLp.toLp 2 fun z : Qubits (q+(q+a)) =>
              if z ∘ Fin.castAddEmb (q+a) = natToBits q k ∧
                (∀ j : Fin a, z (Fin.natAdd q (Fin.natAdd q j)) = false) then
                discreteHermiteKet q k (fun j => z (Fin.natAdd q (j.castAdd a))) else 0)
            ‖act P.unitary input - tagged‖ ≤ δ/2 := by
  obtain ⟨Cg,Cs,hCg,hCs,h⟩ := qht_prepare_tagged_basis
  refine ⟨Cg,Cs,hCg,hCs,?_⟩
  intro D q hD hDq δ hδ hδ' hlog hgrid
  obtain ⟨a₀, ha₀⟩ := h D q hD hDq δ hδ hδ' hlog hgrid
  refine ⟨a₀, ?_⟩
  intro a ha
  obtain ⟨P, hPsize, hP⟩ := ha₀ a ha
  refine ⟨P, hPsize, ?_⟩
  intro c hc input tagged
  let I (k : Fin D) : EuclideanSpace ℂ (Qubits (q+(q+a))) :=
    ket (Fin.append (natToBits q k) (fun _ : Fin (q+a) => false))
  let T (k : Fin D) : EuclideanSpace ℂ (Qubits (q+(q+a))) :=
    WithLp.toLp 2 fun z =>
      if z ∘ Fin.castAddEmb (q+a) = natToBits q k ∧
        (∀ j : Fin a, z (Fin.natAdd q (Fin.natAdd q j)) = false) then
        discreteHermiteKet q k (fun j => z (Fin.natAdd q (j.castAdd a))) else 0
  let e (k : Fin D) := act P.unitary (I k) - T k
  have herror (k : Fin D) : ‖e k‖ ≤ δ/2 := (hP k).1
  have hsupport (k : Fin D) (z : Qubits (q+(q+a)))
      (hz : z ∘ Fin.castAddEmb (q+a) ≠ natToBits q k) :
      e k z = 0 := by
    have hz' : act P.unitary (I k) z = 0 := (hP k).2 z hz
    change act P.unitary (I k) z - T k z = 0
    have htag : T k z = 0 := by
      change (if z ∘ Fin.castAddEmb (q+a) = natToBits q k ∧
        (∀ j : Fin a, z (Fin.natAdd q (Fin.natAdd q j)) = false) then
        discreteHermiteKet q k (fun j => z (Fin.natAdd q (j.castAdd a))) else 0) = 0
      exact if_neg (fun he => hz he.1)
    rw [hz', htag, sub_zero]
  have hinj (i j : Fin D) (hij : natToBits q i = natToBits q j) : i = j := by
    apply Fin.ext
    have hbits := congrArg (bitsEquivFin q) hij
    simpa [natToBits, Nat.mod_eq_of_lt (i.isLt.trans_le hDq),
      Nat.mod_eq_of_lt (j.isLt.trans_le hDq)] using congrArg Fin.val hbits
  have hdisjoint (i j : Fin D) (z : Qubits (q+(q+a)))
      (hi : (c i • e i) z ≠ 0) (hj : (c j • e j) z ≠ 0) : i = j := by
    apply hinj i j
    have ht (l : Fin D) (hl : (c l • e l) z ≠ 0) :
        z ∘ Fin.castAddEmb (q+a) = natToBits q l := by
      by_contra hn
      apply hl
      rw [PiLp.smul_apply, hsupport l z hn, smul_zero]
    exact (ht i hi).symm.trans (ht j hj)
  change ‖act P.unitary (∑ k, c k • I k) - ∑ k, c k • T k‖ ≤ δ/2
  rw [act_sum, ← Finset.sum_sub_distrib]
  simp_rw [act_smul, ← smul_sub]
  change ‖∑ k : Fin D, c k • e k‖ ≤ δ/2
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [disjoint_coordinate_norm_sq _ hdisjoint]
  simp_rw [norm_smul, mul_pow]
  calc
    _ ≤ ∑ k : Fin D, ‖c k‖^2 * (δ/2)^2 := by
      exact Finset.sum_le_sum (fun k _ => mul_le_mul_of_nonneg_left
        ((sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr (herror k)) (by positivity))
    _ = (δ/2)^2 := by rw [← Finset.sum_mul, hc, one_mul]
