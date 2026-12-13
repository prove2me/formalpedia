-- Prove2me | Definitions.hex_c2.hex_6a.Def_COAICombinatoricsContingencyTablesTransportFiniteChoiceFibres
-- name    : COAICombinatoricsContingencyTablesTransportFiniteChoiceFibres
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-13T04:43:56.39696+00:00
-- url     : https://prove2.me/theorems/c26a9135-6b2c-5624-8ead-e73fcf9c7c98
-- title:
--   Contingency COAICombinatoricsContingencyTablesTransportFiniteChoiceFibres
-- statement:
--   Part of the contingency-table chain construction (energy comparisons and the 152*d^5 inverse-gap bound for the ideal auxiliary chain, d=10+(m+1)(n+1), U=2, L=100d^2), mvp593/math contingency-tables retargeted to Lean v4.33.1.
-- source:
--   mvp593/math contingency-tables/publish (Apache-2.0). Retargeted v4.34.1->v4.33.1 (Basic imports, ite/dite/prod renames, Bool.eq_true_of_ne_false removal, convert fixes; CommonBases custom tactics control/cc/ec expanded to repeat-first blocks and file split for 1MiB cap).

import Definitions.hex_97.hex_e1.Def_COAICombinatoricsContingencyTablesTransportFinitePartitionVariance

namespace OAI

/-! # Finite fibre sums with their literal subtype enumeration -/

namespace ContingencyTables.FiniteExposureVariance

open scoped BigOperators Classical

lemma double_fibreWeight_mul {X C D : Type*} (w H : X → ℝ)
    (π : X → C) (ρ : X → D) (c : C) (d : D) (x : X) :
    fibreWeight (fibreWeight (fun a => w a*H a) π c) ρ d x=
      fibreWeight (fibreWeight w π c) ρ d x*H x := by
  rw [fibreWeight_pair,fibreWeight_mul,← fibreWeight_pair]

theorem double_fibre_sum {X C D : Type*} [Fintype X]
    (w : X → ℝ) (π : X → C) (ρ : X → D) (c : C) (d : D)
    [Fintype {x : X // π x=c ∧ ρ x=d}] :
    (∑ x,fibreWeight (fibreWeight w π c) ρ d x)=
      ∑ x : {x : X // π x=c ∧ ρ x=d},w x.val := by
  have he (x : X) : fibreWeight (fibreWeight w π c) ρ d x=
      if π x=c ∧ ρ x=d then w x else 0 := by
    unfold fibreWeight
    by_cases hp : π x=c <;> by_cases hρ : ρ x=d <;>
      simp only [hp,hρ,↓reduceIte,and_self,false_and,and_false]
  calc
    _ = ∑ x,if π x=c ∧ ρ x=d then w x else 0 := Finset.sum_congr rfl (fun x _ => he x)
    _ = ∑ x ∈ Finset.univ.filter (fun x => π x=c ∧ ρ x=d),w x := (Finset.sum_filter _ _).symm
    _ = _ := Finset.sum_subtype _ (by simp) w

end ContingencyTables.FiniteExposureVariance

end OAI


