-- Prove2me | solution 1 for SensitivityPhysicalLowPacking.directedConflict_card
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-28T19:21:30.71113+00:00
-- url     : https://prove2.me/submissions/bf483ccb-bb0a-4c6d-a698-ba3e62525a7a

import Definitions.hex_02.hex_28.Def_Sensitivity214439_PairedSemantic_Solutions_ActiveSocketMacroGeometry
import Definitions.hex_f5.hex_02.Def_Sensitivity214439_PairedSemantic_Solutions_LowPackingCliqueBounds
import Definitions.hex_7d.hex_2a.Def_Sensitivity214439_PairedSemantic_Solutions_PhysicalLowPacking
import Lean.Elab.Tactic.Omega
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Ring.Fin
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Combinatorics.SimpleGraph.Extremal.Turan
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Filter
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.Sort
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Prod.Lex
import Mathlib.Data.Real.Basic
import Mathlib.Data.ZMod.Defs
import Mathlib.Tactic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto

namespace Sensitivity213981Formal.TournamentHighRows
end Sensitivity213981Formal.TournamentHighRows
namespace SensitivityActiveSocketGeometry
end SensitivityActiveSocketGeometry
namespace SensitivityHighHeadGuardBridge
end SensitivityHighHeadGuardBridge
namespace SensitivityLowPacking
end SensitivityLowPacking
namespace SensitivityMarkedSocketPopulation
end SensitivityMarkedSocketPopulation
namespace SensitivityPhysicalLowPacking
end SensitivityPhysicalLowPacking
namespace SensitivityRankedConstruction
end SensitivityRankedConstruction
namespace SensitivityTournamentBudgets
end SensitivityTournamentBudgets


/-! Exact passage from low physical rows to the macro multiplicity packing.
The loss of an internal tournament edge costs one guard at its source, while an
external macro conflict costs every occupied physical row at its destination. -/
open SensitivityPhysicalLowPacking
open scoped Classical BigOperators
open SensitivityLowPacking SensitivityRankedConstruction SensitivityHighHeadGuardBridge
open SensitivityActiveSocketGeometry SensitivityMarkedSocketPopulation
open Sensitivity213981Formal.TournamentHighRows SensitivityTournamentBudgets
set_option autoImplicit false
variable {M B I Color : Type} [Fintype M] [Fintype B] {L : ℕ}


theorem _root_.solution (rows : Finset (M × B)) (macroArc : M → M → Prop)
    (label : M → M → Bool) (internalArc : B → B → Prop) (hirr : ∀ b, ¬internalArc b b)
    (pin : M → Bool) (v : M × B) :
    (rows.filter (DirectedConflict macroArc label internalArc (fun u => pin u.1) v)).card =
      ((fiber rows v.1).filter (internalArc v.2)).card +
      weightedOut (macroConflict macroArc label pin) Finset.univ (macroCount rows) v.1  := by
  classical
  set A := rows.filter (DirectedConflict macroArc label internalArc (fun u => pin u.1) v) with hA
  rw [← Finset.card_filter_add_card_filter_not (s := A) (fun w => w.1 = v.1)]
  congr 1
  · refine Finset.card_bij (fun w _ => w.2) ?_ ?_ ?_
    · intro w hw
      rw [Finset.mem_filter, hA, Finset.mem_filter] at hw
      obtain ⟨⟨hr, harc, _⟩, he⟩ := hw
      rw [Finset.mem_filter]
      refine ⟨?_, ?_⟩
      · unfold fiber
        rw [Finset.mem_filter]
        exact ⟨Finset.mem_univ _, by rw [← he]; exact hr⟩
      · rcases harc with h | h
        · exact absurd he h.1
        · exact h.2.2
    · intro a ha b hb hab
      rw [Finset.mem_filter] at ha hb
      exact Prod.ext (ha.2.trans hb.2.symm) hab
    · intro b hb
      rw [Finset.mem_filter] at hb
      unfold fiber at hb
      rw [Finset.mem_filter] at hb
      refine ⟨(v.1, b), ?_, rfl⟩
      rw [Finset.mem_filter, hA, Finset.mem_filter]
      have hne : b ≠ v.2 := fun e => hirr v.2 (by have h := hb.2; rw [e] at h; exact h)
      refine ⟨⟨hb.1.2, Or.inr ⟨rfl, hne, hb.2⟩, ?_⟩, rfl⟩
      unfold pairedCheck
      rw [if_pos rfl]
      cases pin v.1 <;> simp
  · unfold weightedOut
    have hmap : ∀ w ∈ A.filter (fun w => ¬ w.1 = v.1), w.1 ∈ Finset.univ.filter (macroConflict macroArc label pin v.1) := by
      intro w hw
      rw [Finset.mem_filter, hA, Finset.mem_filter] at hw
      obtain ⟨⟨_, harc, hin⟩, he⟩ := hw
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      unfold pairedCheck at hin
      rw [if_neg he, Finset.mem_singleton, Prod.mk.injEq] at hin
      rcases harc with h | h
      · exact ⟨h.1, h.2, hin.2.symm⟩
      · exact absurd h.1 he
    rw [Finset.card_eq_sum_card_fiberwise hmap]
    refine Finset.sum_congr rfl (fun m hm => ?_)
    rw [Finset.mem_filter] at hm
    obtain ⟨_, hne, harc, hlab⟩ := hm
    unfold macroCount
    refine Finset.card_bij (fun w _ => w.2) ?_ ?_ ?_
    · intro w hw
      rw [Finset.mem_filter, Finset.mem_filter, hA, Finset.mem_filter] at hw
      unfold fiber
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, by rw [← hw.2]; exact hw.1.1.1⟩
    · intro a ha b hb hab
      rw [Finset.mem_filter] at ha hb
      exact Prod.ext (ha.2.trans hb.2.symm) hab
    · intro b hb
      unfold fiber at hb
      rw [Finset.mem_filter] at hb
      refine ⟨(m, b), ?_, rfl⟩
      rw [Finset.mem_filter, Finset.mem_filter, hA, Finset.mem_filter]
      refine ⟨⟨⟨hb.2, Or.inl ⟨hne, harc⟩, ?_⟩, hne⟩, rfl⟩
      unfold pairedCheck
      rw [if_neg hne, Finset.mem_singleton]
      simp only [hlab]


