-- Prove2me | solution 1 for EnvyFreeCakeCore.contiguous_cuts_telescope
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T09:07:44.484041+00:00
-- url     : https://prove2.me/submissions/6d7af00d-af15-4da9-a379-6b651216d29e

import Definitions.hex_22.hex_87.Def_EnvyFreeCakeCore_86AS8D

open EnvyFreeCakeCore

theorem solution :
    ∀ (n : Nat) (c : Fin (n + 1) → Int),
      sumFin (fun i : Fin n => c i.succ - c i.castSucc) = c (Fin.last n) - c ⟨0, Nat.zero_lt_succ n⟩ := by
  intro n
  induction n with
  | zero =>
    intro c
    unfold sumFin
    have h0 : (Fin.last 0 : Fin 1) = ⟨0, Nat.zero_lt_succ 0⟩ := by apply Fin.ext; rfl
    rw [h0]; omega
  | succ n ih =>
    intro c
    unfold sumFin
    have hpre := ih (fun k : Fin (n + 1) => c k.castSucc)
    have hcast : (fun i : Fin n => c i.castSucc.succ - c i.castSucc.castSucc) =
                 (fun i : Fin n => c i.succ.castSucc - c i.castSucc.castSucc) := by
      funext i
      have heq : i.castSucc.succ = i.succ.castSucc := by apply Fin.ext; rfl
      rw [heq]
    dsimp only
    rw [hcast, hpre]
    have hlast : (Fin.last n).castSucc = (Fin.last n).castSucc := rfl
    have hlast2 : (Fin.last n).succ = Fin.last (n + 1) := by apply Fin.ext; rfl
    have hzero : (⟨0, Nat.zero_lt_succ n⟩ : Fin (n + 1)).castSucc = ⟨0, Nat.zero_lt_succ (n + 1)⟩ := by
      apply Fin.ext; rfl
    rw [hlast2, hzero]
    omega
