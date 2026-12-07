-- Prove2me | solution 1 for ForcedGapPS.Methods.second_class_eq_max_complementary
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-07T15:20:52.672872+00:00
-- url     : https://prove2.me/submissions/ee2ada14-e643-49b0-890f-7de457c22759

import Mathlib
import Definitions.hex_44.hex_eb.Def_ForcedGapPS_Methods_DecodingProblem

open Matrix

open ForcedGapPS.Methods in
theorem solution {M N K : ℕ} (hK : 0 < K) (D : DecodingProblem M N K)
    (σ : Fin M → ZMod 2) (lstar : Fin K → ZMod 2) (hstar : D.IsMostLikelyClass σ lstar) :
    (∀ lam : Fin K → ZMod 2, lam ≠ lstar → ∃ i, lam i ≠ lstar i) ∧
      D.secondValue σ lstar = ⨆ i : Fin K, D.compValue σ lstar i := by
  have p1 : ∀ lam : Fin K → ZMod 2, lam ≠ lstar → ∃ i, lam i ≠ lstar i := by
    intro lam h; by_contra hc; push_neg at hc; exact h (funext hc)
  refine ⟨p1, ?_⟩
  have hflip : ∀ i : Fin K, Function.update lstar i (lstar i + 1) i ≠ lstar i := by
    intro i; rw [Function.update_self]; intro h
    have : (1 : ZMod 2) = 0 := by linear_combination h
    exact absurd this (by decide)
  haveI : Nonempty (Fin K) := ⟨⟨0, hK⟩⟩
  have hne2 : ∀ i, Nonempty {mu : Fin K → ZMod 2 // mu i ≠ lstar i} :=
    fun i => ⟨⟨_, hflip i⟩⟩
  haveI : Nonempty {mu : Fin K → ZMod 2 // mu ≠ lstar} :=
    ⟨⟨Function.update lstar ⟨0, hK⟩ (lstar ⟨0, hK⟩ + 1), fun h => hflip ⟨0, hK⟩ (by rw [h])⟩⟩
  have hb1 : BddAbove (Set.range fun mu : {mu : Fin K → ZMod 2 // mu ≠ lstar} => D.classProb σ mu) :=
    (Set.finite_range _).bddAbove
  have hb2 : ∀ i, BddAbove (Set.range fun mu : {mu : Fin K → ZMod 2 // mu i ≠ lstar i} =>
      D.classProb σ mu) := fun i => (Set.finite_range _).bddAbove
  have hb3 : BddAbove (Set.range fun i : Fin K => D.compValue σ lstar i) :=
    (Set.finite_range _).bddAbove
  apply le_antisymm
  · unfold DecodingProblem.secondValue
    refine ciSup_le fun mu => ?_
    obtain ⟨i, hi⟩ := p1 mu.1 mu.2
    refine le_trans ?_ (le_ciSup hb3 i)
    unfold DecodingProblem.compValue
    exact le_ciSup (hb2 i) ⟨mu.1, hi⟩
  · refine ciSup_le fun i => ?_
    haveI := hne2 i
    unfold DecodingProblem.compValue
    refine ciSup_le fun mu => ?_
    unfold DecodingProblem.secondValue
    exact le_ciSup hb1 ⟨mu.1, fun h => mu.2 (by rw [h])⟩
