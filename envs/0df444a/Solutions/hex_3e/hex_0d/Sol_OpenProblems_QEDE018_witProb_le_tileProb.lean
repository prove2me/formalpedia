-- Prove2me | solution 1 for OpenProblems.QEDE018.witProb_le_tileProb
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-05T18:19:17.076135+00:00
-- url     : https://prove2.me/submissions/c367f5e4-0f0b-417b-99ca-e6fc1324657f

import Mathlib
import Definitions.hex_e1.hex_3e.Def_QED_E018
import Definitions.hex_59.hex_76.Def_QEDE018_witness

namespace OpenProblems.QEDE018

/-- A nonempty periodic witness yields a tiling of the whole integer plane. -/
theorem tiles_of_hasSmallWitness {c n K : ℕ} {T : Fin n → Fin 4 → Fin c}
    (h : HasSmallWitness T K) : Tiles T := by
  obtain ⟨a, ha, _, φ, r, u, hcomm, _, hmatch⟩ := h
  let t : Fin a := ⟨0, ha⟩
  refine ⟨fun p => φ ((r ^ p.1 * u ^ p.2) t), ?_⟩
  intro x y
  have he : r ^ (x + 1) * u ^ y = r * (r ^ x * u ^ y) := by
    rw [add_comm x 1, zpow_add, zpow_one, mul_assoc]
  have hn : r ^ x * u ^ (y + 1) = u * (r ^ x * u ^ y) := by
    rw [add_comm y 1, zpow_add, zpow_one, ← mul_assoc,
      (hcomm.zpow_left x).eq, mul_assoc]
  constructor
  · change T (φ ((r ^ x * u ^ y) t)) 1 = T (φ ((r ^ (x + 1) * u ^ y) t)) 3
    rw [he, Equiv.Perm.mul_apply]
    exact (hmatch ((r ^ x * u ^ y) t)).1
  · change T (φ ((r ^ x * u ^ y) t)) 0 = T (φ ((r ^ x * u ^ (y + 1)) t)) 2
    rw [hn, Equiv.Perm.mul_apply]
    exact (hmatch ((r ^ x * u ^ y) t)).2

/-- The probability of admitting a bounded-size periodic witness is at most the tiling probability. -/
theorem witProb_le_tileProb (c n K : ℕ) : witProb c n K ≤ tileProb c n := by
  unfold witProb tileProb
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast Nat.card_le_card_of_injective
    (fun T : {T : Fin n → Fin 4 → Fin c // HasSmallWitness T K} =>
      (⟨T.1, tiles_of_hasSmallWitness T.2⟩ : {T : Fin n → Fin 4 → Fin c // Tiles T}))
    (fun _ _ h => Subtype.ext (congrArg (fun T : {T : Fin n → Fin 4 → Fin c // Tiles T} => T.1) h))

end OpenProblems.QEDE018

theorem solution (c n K : ℕ) : OpenProblems.QEDE018.witProb c n K ≤ OpenProblems.QEDE018.tileProb c n :=
  OpenProblems.QEDE018.witProb_le_tileProb c n K
