-- Prove2me | solution 1 for QuantumLTF.Membership.Supplement.clean_one_register_qht
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-03T23:45:35.870426+00:00
-- url     : https://prove2.me/submissions/0947c49c-851c-48ab-ac51-37cb3d395bac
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
import Theorems.hex_e9.hex_28.Thm_QuantumLTF_Membership_Supplement_clean_qht_tagged_synthesis_and_erasure
open QAlgorithms QuantumLTF.Membership QuantumLTF.Example QuantumLTF.Membership.Supplement Classical
open Thm49Primitives
theorem solution :
    ∃ Cg Cs : ℝ, 0 < Cg ∧ 0 < Cs ∧
      ∀ D q : ℕ, 2 ≤ D → D ≤ 2^q →
      ∀ δ : ℝ, 0 < δ → δ < 1/2 → Real.log (1/δ) < D →
        Cg*(D:ℝ)^(9/4:ℝ)*(1/δ)^(13/4:ℝ) ≤ (2:ℝ)^q →
        ∃ (a : ℕ) (U : Circuit gates12 (q+a)),
          (U.size : ℝ) ≤ Cs*Real.log ((2:ℝ)^q)^3*Real.log (1/δ) ∧
          ∀ c : Fin D → ℂ, (∑ k, ‖c k‖^2) = 1 →
            ‖act U.unitary (∑ k : Fin D, c k •
                ket (Fin.append (natToBits q k) (fun _ : Fin a => false))) -
              ∑ k : Fin D, c k • (WithLp.toLp 2 fun z : Qubits (q+a) =>
                if ∀ j : Fin a, z (Fin.natAdd q j) = false then
                  discreteHermiteKet q k (z ∘ Fin.castAddEmb a) else 0)‖ ≤ δ := by
  classical
  obtain ⟨Cg,Cs,hCg,hCs,h⟩ := clean_qht_tagged_synthesis_and_erasure
  refine ⟨Cg,2*Cs,hCg,by positivity,?_⟩
  intro D q hD hDq δ hδ hδ' hlog hgrid
  obtain ⟨a,P,Q,hP,hQ,hPQ⟩ := h D q hD hDq δ hδ hδ' hlog hgrid
  refine ⟨q+a,P++Q,?_,?_⟩
  · have hsize : Circuit.size (P++Q) = P.size+Q.size := by simp [Circuit.size]
    rw [hsize,Nat.cast_add]
    linarith only [hP,hQ,show (2*Cs)*Real.log ((2:ℝ)^q)^3*Real.log (1/δ) =
      2*(Cs*Real.log ((2:ℝ)^q)^3*Real.log (1/δ)) by ring]
  · intro c hc
    obtain ⟨hp,hq⟩ := hPQ c hc
    rw [circuit_unitary_append,act_mul]
    let I : EuclideanSpace ℂ (Qubits (q+(q+a))) :=
      ∑ k : Fin D, c k • ket (Fin.append (natToBits q k) (fun _ : Fin (q+a) => false))
    let T : EuclideanSpace ℂ (Qubits (q+(q+a))) :=
      ∑ k : Fin D, c k • (WithLp.toLp 2 fun z : Qubits (q+(q+a)) =>
        if z ∘ Fin.castAddEmb (q+a) = natToBits q k ∧
          (∀ j : Fin a, z (Fin.natAdd q (Fin.natAdd q j)) = false) then
          discreteHermiteKet q k (fun j => z (Fin.natAdd q (j.castAdd a))) else 0)
    let E : EuclideanSpace ℂ (Qubits (q+(q+a))) :=
      ∑ k : Fin D, c k • (WithLp.toLp 2 fun z : Qubits (q+(q+a)) =>
        if ∀ j : Fin (q+a), z (Fin.natAdd q j) = false then
          discreteHermiteKet q k (z ∘ Fin.castAddEmb (q+a)) else 0)
    change ‖act Q.unitary (act P.unitary I) - E‖ ≤ δ
    have hfirst : ‖act Q.unitary (act P.unitary I) - act Q.unitary T‖ ≤ δ/2 := by
      rw [← Thm49Primitives.act_sub,
        act_norm_of_mem_unitaryGroup (Thm49Primitives.circuit_unitary_mem_unitaryGroup Q)]
      exact hp
    exact (norm_sub_le_norm_sub_add_norm_sub _ (act Q.unitary T) _).trans
      (by linarith only [hfirst,show ‖act Q.unitary T-E‖ ≤ δ/2 from hq])
