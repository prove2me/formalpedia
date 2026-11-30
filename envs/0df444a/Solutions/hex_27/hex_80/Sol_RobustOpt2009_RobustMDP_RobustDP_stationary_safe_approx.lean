-- Prove2me | solution 1 for RobustOpt2009.RobustMDP.RobustDP.stationary_safe_approx
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T22:22:25.37483+00:00
-- url     : https://prove2.me/submissions/e85b03a5-fac3-433f-9174-25d617b3df02

import Definitions.hex_4d.hex_1a.Def_RobustOpt2009_RobustMDP_Robust
import Theorems.hex_65.hex_9d.Thm_RobustOpt2009_RobustMDP_RobustDP_policy_evaluation
import Theorems.hex_b7.hex_19.Thm_RobustOpt2009_RobustMDP_RobustDP_saddle_value

open RobustOpt2009.RobustMDP

theorem solution {n m N : ℕ} [Nonempty (Fin m)] (M : Robust.Model n m N)
    (R : Fin n → Fin m → Set (Fin n → ℝ)) (hR : ∀ t i a, M.rows t i a = R i a)
    (hRne : ∀ i a, (R i a).Nonempty) (q : Fin n → ℝ) (hq : ∀ i, 0 ≤ q i) :
    sInf (Set.range fun u : Robust.Control n m N =>
        sSup (Set.range fun p : {p : Fin n → Fin m → Fin n → ℝ // ∀ i a, p i a ∈ R i a} =>
          Robust.costFrom M.toData u (fun _ => p.val) 0 q)) ≤
      sInf (Set.range fun u : Robust.Control n m N => Robust.worstCost M u 0 q) ∧
    sInf (Set.range fun u : Robust.Control n m N => Robust.worstCost M u 0 q) =
      ∑ i, q i * Robust.robustValue M 0 i := by
  have hS := (RobustDP.saddle_value M 0 q hq).1
  have hpsi := hS.csInf_eq
  refine ⟨?_, hpsi⟩
  rw [hpsi]
  obtain ⟨u0, hu0⟩ := hS.1
  simp only at hu0
  have hb : BddBelow (Set.range fun u : Robust.Control n m N =>
      sSup (Set.range fun p : {p : Fin n → Fin m → Fin n → ℝ // ∀ i a, p i a ∈ R i a} =>
        Robust.costFrom M.toData u (fun _ => p.val) 0 q)) := (Set.finite_range _).bddBelow
  refine le_trans (csInf_le hb ⟨u0, rfl⟩) ?_
  simp only
  choose p0 hp0 using hRne
  have : Nonempty {p : Fin n → Fin m → Fin n → ℝ // ∀ i a, p i a ∈ R i a} := ⟨⟨p0, hp0⟩⟩
  refine csSup_le (Set.range_nonempty _) ?_
  rintro _ ⟨p, rfl⟩
  have hPE := RobustDP.policy_evaluation M u0 0 q hq
  let P : Robust.Nature M := ⟨fun _ => p.val, fun t i a => by rw [hR]; exact p.2 i a⟩
  rw [← hu0]
  exact le_csSup hPE.bddAbove ⟨P, rfl⟩
