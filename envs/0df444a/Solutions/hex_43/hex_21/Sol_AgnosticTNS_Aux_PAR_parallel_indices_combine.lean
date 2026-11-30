-- Prove2me | solution 1 for AgnosticTNS.Aux.PAR.parallel_indices_combine
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T19:09:18.651185+00:00
-- url     : https://prove2.me/submissions/7e1b6853-2d51-4b2f-b127-85487c0604f5

import Mathlib
import Definitions.hex_02.hex_c6.Def_AgnosticTNS_TNS

open Classical
open AgnosticTNS

theorem solution {n d : ℕ} (G : SimpleGraph (Fin n)) (m : G.edgeSet → ℕ)
    (q : (e : G.edgeSet) → Fin (m e) → ℕ) (ψ : (Fin n → Fin d) → ℂ) :
    ψ ∈ TNS d G (fun e => ∏ k, q e k) ↔
      ((∃ φ : (v : Fin n) → Fin d → ((e : G.incidenceSet v) →
          (k : Fin (m ⟨e.1, G.incidenceSet_subset v e.2⟩)) →
            Fin (q ⟨e.1, G.incidenceSet_subset v e.2⟩ k)) → ℂ,
        ψ = fun i => ∑ j : (e : G.edgeSet) → (k : Fin (m e)) → Fin (q e k),
          ∏ v : Fin n, φ v (i v) (fun e => j ⟨e.1, G.incidenceSet_subset v e.2⟩)) ∧
        ∑ x, ‖ψ x‖ ^ 2 = 1) := by
  classical
  let E : (e : G.edgeSet) → (((k : Fin (m e)) → Fin (q e k)) ≃ Fin (∏ k, q e k)) :=
    fun e => finPiFinEquiv
  let EE : ((e : G.edgeSet) → (k : Fin (m e)) → Fin (q e k)) ≃
      ((e : G.edgeSet) → Fin (∏ k, q e k)) := Equiv.piCongrRight E
  constructor
  · rintro ⟨⟨φ', rfl⟩, hn⟩
    refine ⟨⟨fun v a jl => φ' v a (fun e => E ⟨e.1, G.incidenceSet_subset v e.2⟩ (jl e)), ?_⟩, hn⟩
    funext i
    unfold tnState
    symm
    exact Fintype.sum_equiv EE _ _ (fun j => rfl)
  · rintro ⟨⟨φ, rfl⟩, hn⟩
    refine ⟨⟨fun v a jl => φ v a (fun e => (E ⟨e.1, G.incidenceSet_subset v e.2⟩).symm (jl e)), ?_⟩, hn⟩
    funext i
    unfold tnState
    refine Fintype.sum_equiv EE _ _ (fun j => ?_)
    apply Finset.prod_congr rfl
    intro v _
    congr 1
    funext e
    simp [EE]
