-- Prove2me | solution 1 for HKOT23.FiniteSampler.seed_code_multiplexer
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-12T17:27:01.347375+00:00
-- url     : https://prove2.me/submissions/6e77d346-ab77-4a32-8534-c8c9cf77b8a1

import Mathlib
import Theorems.hex_f3.hex_aa.Thm_HKOT23_FiniteSampler_compose_seeded_physical_circuits

set_option autoImplicit false
set_option linter.all false

open QAlgorithms QuantumLTF.Membership Matrix HKOT23.FiniteSampler

private theorem matchingProduct {I R : Type*} [DecidableEq I] [Monoid R]
    (M : I → R) (i : I) (l : List I) (hl : l.Nodup) :
    (l.map (fun j => if i=j then M j else 1)).prod = if i ∈ l then M i else 1 := by
  induction l with
  | nil => simp
  | cons j l ih =>
    obtain ⟨hj,hl₀⟩ := List.nodup_cons.mp hl
    by_cases H : i=j
    · subst j
      simp [ih hl₀,hj]
    · simp [H,Ne.symm H,ih hl₀]

private theorem sum_size_bound {I : Type*} (C : I → ℕ) (K : ℕ)
    (hC : ∀ i, C i ≤ K) (l : List I) : (l.map C).sum ≤ l.length*K := by
  induction l with
  | nil => simp
  | cons i l ih =>
      simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.add_mul,one_mul]
      exact add_le_add (hC i) ih |>.trans_eq (Nat.add_comm _ _)

open Classical in
theorem solution (h s b a K : ℕ) (loc : Fin h ↪ Fin s)
    (M : Qubits h → Matrix (Qubits b) (Qubits b) ℂ)
    (D : Qubits h → Circuit gates12 (s+b+a))
    (hD : ∀ w, (D w).size ≤ K)
    (hAct : ∀ (pat : Qubits h) (r r' : Qubits s) (x y : Qubits b) (z : Qubits a),
      (D pat).unitary (Fin.append (Fin.append r' y) z)
        (Fin.append (Fin.append r x) (fun _ => false)) =
        if r'=r ∧ z=(fun _ => false)
          then (if r ∘ loc=pat then M pat else 1) y x else 0) :
    ∃ C : Circuit gates12 (s+b+a), C.size ≤ (2^h)*K ∧
      ∀ (r r' : Qubits s) (x y : Qubits b) (z : Qubits a),
        C.unitary (Fin.append (Fin.append r' y) z) (Fin.append (Fin.append r x) (fun _ => false)) =
          if r'=r ∧ z=(fun _ => false) then M (r ∘ loc) y x else 0 := by
  classical
  let ports : List (Qubits h) := (Finset.univ : Finset (Qubits h)).toList
  let entry (pat : Qubits h) := ((fun r : Qubits s => if r ∘ loc=pat then M pat else 1),D pat)
  let l := ports.map entry
  have hL : ∀ T ∈ l, ∀ (r r' : Qubits s) (x y : Qubits b) (z : Qubits a),
      T.2.unitary (Fin.append (Fin.append r' y) z)
        (Fin.append (Fin.append r x) (fun _ => false)) =
        if r'=r ∧ z=(fun _ => false) then T.1 r y x else 0 := by
    intro T ht
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp ht
    exact hAct j
  obtain ⟨C,hC,hU⟩ := compose_seeded_physical_circuits s b a l hL
  have hPorts : ports.length=2^h := by
    rw [show ports.length = Fintype.card (Qubits h) by simp [ports]]
    exact Fintype.card_congr (bitsEquivFin h) |>.trans (Fintype.card_fin _)
  refine ⟨C,?_,?_⟩
  · rw [hC]
    have H := sum_size_bound (fun w => (D w).size) K hD ports
    simpa only [l,entry,List.map_map,Function.comp_def,hPorts] using H
  · intro r r' x y z
    have H := hU r r' x y z
    have E : ((l.map (fun T => T.1 r)).reverse.prod) = M (r ∘ loc) := by
      change ((ports.map entry |>.map (fun T => T.1 r)).reverse.prod) = _
      rw [List.map_map,← List.map_reverse]
      change (ports.reverse.map (fun j => if r ∘ loc=j then M j else 1)).prod = _
      rw [matchingProduct M (r ∘ loc) ports.reverse (List.nodup_reverse.mpr (Finset.nodup_toList _)),if_pos (by simp [ports])]
    rw [E] at H
    exact H
