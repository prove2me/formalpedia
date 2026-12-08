-- Prove2me | solution 1 for PolytopeXCCore.simplex_slack_exact_fact
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T14:36:42.104867+00:00
-- url     : https://prove2.me/submissions/bb3b5766-49fe-491e-bf2c-905fb0d95bc0

import Definitions.hex_7e.hex_81.Def_PolytopeXCCore_91XS5S
import Theorems.hex_eb.hex_e2.Thm_PolytopeXCCore_sumFin_zero

open PolytopeXCCore

theorem solution (d : Nat) :
    HasNonnegFact (simplexSlack d) (d + 1) := by
  let U : Fin (d + 1) → Fin (d + 1) → Int := fun i k => if i = k then 1 else 0
  let V : Fin (d + 1) → Fin (d + 1) → Int := fun k j => if k = j then 1 else 0
  have hsum_single : ∀ {m : Nat} (f : Fin m → Int) (k0 : Fin m),
      (∀ k, k ≠ k0 → f k = 0) → sumFin f = f k0 := by
    intro m
    induction m with
    | zero => intro _ k0; exact Fin.elim0 k0
    | succ m ih =>
      intro f k0 hrest
      unfold sumFin
      by_cases hlast : k0 = Fin.last m
      · subst hlast
        have hz : sumFin (fun k : Fin m => f k.castSucc) = 0 := by
          apply sumFin_zero
          intro k
          apply hrest k.castSucc
          intro heq
          have hv := congrArg Fin.val heq
          dsimp [Fin.castSucc, Fin.last] at hv
          omega
        rw [hz]; omega
      · have hlt : k0.val < m := by
          have hklt := k0.isLt
          have hne : k0.val ≠ m := by intro hv; apply hlast; apply Fin.ext; exact hv
          omega
        let k0' : Fin m := ⟨k0.val, hlt⟩
        have hk0_eq : k0'.castSucc = k0 := by apply Fin.ext; rfl
        have h1 : sumFin (fun k : Fin m => f k.castSucc) = f k0 := by
          have := ih (fun k => f k.castSucc) k0' (by
            intro k hkne
            apply hrest k.castSucc
            intro heq
            apply hkne
            apply Fin.ext
            have hv := congrArg Fin.val heq
            dsimp [Fin.castSucc, k0'] at hv
            exact hv)
          rw [hk0_eq] at this
          exact this
        have h2 : f (Fin.last m) = 0 := hrest (Fin.last m) (fun h => hlast h.symm)
        rw [h1, h2]; omega
  refine ⟨U, V, ?_, ?_, ?_⟩
  · intro i k; dsimp only [U]; split <;> omega
  · intro k j; dsimp only [V]; split <;> omega
  · intro i j
    have hcalc : sumFin (fun k : Fin (d + 1) => U i k * V k j) = U i i * V i j := by
      apply hsum_single _ i
      intro k hkne
      dsimp only [U]
      have hne : i ≠ k := fun h => hkne h.symm
      simp [hne]
    rw [hcalc]
    unfold simplexSlack
    dsimp only [U, V]
    simp
