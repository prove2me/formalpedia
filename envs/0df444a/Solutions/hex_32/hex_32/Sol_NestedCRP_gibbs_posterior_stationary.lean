-- Prove2me | solution 1 for NestedCRP.gibbs_posterior_stationary
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-12T17:03:14.051086+00:00
-- url     : https://prove2.me/submissions/26af0f4a-9c02-42a0-8f8d-d817961a96e7

import Mathlib
import Definitions.hex_41.hex_2c.Def_mm_countable
import Definitions.hex_4f.hex_ae.Def_NestedCRP_posterior
import Definitions.hex_7f.hex_a6.Def_NestedCRP_sweep
import Theorems.hex_3a.hex_74.Thm_NestedCRP_sweep_invariant
import Theorems.hex_1b.hex_4e.Thm_NestedCRP_sweep_irreducible_aperiodic
import Theorems.hex_ef.hex_3a.Thm_MarkovMixing_positive_recurrent_iff_stationary
import Theorems.hex_70.hex_4b.Thm_MarkovMixing_countable_convergence

open MarkovMixing NestedCRP

theorem solution {V D : ℕ} [NeZero V] (H : Hyper) (C : Corpus V D) :
    IsStationaryC (sweep H C) (posterior H C) ∧
      (∀ p : C.State → ℝ, IsStationaryC (sweep H C) p → p = posterior H C) ∧
      ∀ x : C.State, Filter.Tendsto
        (fun t => tvDistC (fun y => stepPow (sweep H C) t x y) (posterior H C))
        Filter.atTop (nhds 0) := by
  have ⟨_, _, hstoch, hstat⟩ := sweep_invariant H C
  have ⟨hirr, hap⟩ := sweep_irreducible_aperiodic H C
  let T₀ : NestedCRP.Tree D :=
    { part := fun ℓ => if ℓ = 0 then ⊤ else ⊥
      root := by simp
      antitone := by
        intro a b hab
        by_cases ha : a = 0
        · subst ha; simp
        · have hb : b ≠ 0 := by omega
          simp [ha, hb]
      separated := ⟨1, by simp⟩ }
  let x₀ : C.State := (T₀, fun _ _ => 0)
  have hpos : PositiveRecurrent (sweep H C) x₀ :=
    (positive_recurrent_iff_stationary (sweep H C) hstoch hirr x₀).mpr ⟨posterior H C, hstat⟩
  obtain ⟨π, hπ_stat, hπ_uniq, hπ_conv⟩ :=
    countable_convergence (sweep H C) hstoch hirr hap x₀ hpos
  have hEq : posterior H C = π := hπ_uniq (posterior H C) hstat
  rw [hEq]
  exact ⟨hπ_stat, hπ_uniq, hπ_conv⟩
