-- Prove2me | solution 1 for HuffmanMPC.Main.optimum_attained
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-11-28T03:10:18.635247+00:00
-- url     : https://prove2.me/submissions/a78f3c29-e5be-4883-b8bc-720f0bb7fd29

import Definitions.hex_c5.hex_f8.Def_HuffmanMPC_Main_Budgets

set_option autoImplicit false
open HuffmanMPC.Main

theorem solution (a : Frequencies) (ha : Positive a) :
    (∃ c : Fin a.length → List Bool,
      FuchsThesis.Coding.IsInstantaneous c ∧ codeCost a c = optimum a) ∧
    (optimum a : ℝ) = FuchsThesis.Coding.minLength (fun i : Fin a.length => (a[i] : ℝ)) := by
  classical
  let n := a.length
  let c1 : Fin n → List Bool := fun i => List.ofFn (fun j : Fin n => decide (j = i))
  have hc1 : FuchsThesis.Coding.IsInstantaneous c1 := by
    intro x y hxy hp
    have hlen : (c1 x).length = (c1 y).length := by simp [c1]
    have heq := hp.eq_of_length hlen
    have := congrArg (fun l => l[x.val]?) heq
    simp [c1, List.getElem?_ofFn, hxy] at this
  have hne : {v | ∃ c : Fin a.length → List Bool,
      FuchsThesis.Coding.IsInstantaneous c ∧ codeCost a c = v}.Nonempty := ⟨_, c1, hc1, rfl⟩
  obtain ⟨cm, hcm, hcmv⟩ := Nat.sInf_mem hne
  refine ⟨⟨cm, hcm, hcmv⟩, ?_⟩
  symm
  apply IsLeast.csInf_eq
  constructor
  · refine ⟨cm, hcm, ?_⟩
    rw [optimum, ← hcmv, FuchsThesis.Coding.expLength, codeCost]
    push_cast; rfl
  · rintro l ⟨c, hc, rfl⟩
    have h1 : optimum a ≤ codeCost a c := Nat.sInf_le ⟨c, hc, rfl⟩
    have h2 : (codeCost a c : ℝ) = FuchsThesis.Coding.expLength (fun i : Fin a.length => (a[i] : ℝ)) c := by
      rw [FuchsThesis.Coding.expLength, codeCost]; push_cast; rfl
    rw [← h2]; exact_mod_cast h1
