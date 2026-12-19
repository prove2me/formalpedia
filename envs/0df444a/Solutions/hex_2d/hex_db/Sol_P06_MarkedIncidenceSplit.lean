-- Prove2me | solution 1 for P06_MarkedIncidenceSplit
-- status  : ACCEPTED   (prove)
-- author  : @hao jia
-- created : 2026-12-18T20:20:56.946386+00:00
-- url     : https://prove2.me/submissions/d585988d-296f-4bc1-9d05-2ee37f19ecf7

import Definitions.hex_48.hex_3d.Def_P06_MarkedIncidenceModel
import Theorems.hex_c5.hex_be.Thm_P06_MarkedTreeBalancedSeparator
import Theorems.hex_a6.hex_7d.Thm_P06_ActualIncidenceSplitSemantics

namespace MarkedIncidence

open TreewidthEncoding.ActualIncidenceSplit

variable {V C : Type*} [DecidableEq V] [DecidableEq C] [Fintype V] [Fintype C]

/-- Classify an actual graph cut, retaining every occurrence of separator clauses. -/
theorem split_of_cut {clauses : C → List (V × Bool)} {left bag right : Finset (V ⊕ C)}
    (cut : Cut clauses left bag right) : Split clauses left bag := by
  obtain ⟨_, _, _, cover, noCross⟩ := cut
  have memL {x} (h : side left bag x = .left) : x ∈ left := by
    unfold side at h
    split_ifs at h
    assumption
  have memS {x} (h : side left bag x = .separator) : x ∈ bag := by
    unfold side at h
    split_ifs at h
    assumption
  have memR {x} (h : side left bag x = .right) : x ∈ right := by
    have hx : x ∈ left ∪ bag ∪ right := cover.symm ▸ Finset.mem_univ x
    unfold side at h
    split_ifs at h with hl hs
    simpa [hl, hs] using hx
  let vs := varSide left bag
  let cs := clauseSide left bag
  have valid : ValidSides vs cs clauses := by
    constructor
    · intro c hc x hinc hx
      exact noCross (.inr c) (memL hc) (.inl x) (memR hx) hinc
    · intro c hc x hinc hx
      exact noCross (.inl x) (memL hx) (.inr c) (memR hc) hinc
  refine ⟨valid, ?_, P06_ActualIncidenceSplitSemantics vs cs clauses valid⟩
  let f : S vs ⊕ CS cs → ↥bag
    | .inl x => ⟨.inl x.val, memS x.property⟩
    | .inr c => ⟨.inr c.val, memS c.property⟩
  have inj : Function.Injective f := by
    intro x y h
    have eq := congrArg Subtype.val h
    cases x <;> cases y <;> simp [f] at eq ⊢ <;> exact Subtype.ext eq
  simpa [vs, cs] using Fintype.card_le_of_injective f inj

end MarkedIncidence

theorem solution : MarkedIncidence.Statement := by
  intro V C T _ _ _ _ _ _ clauses D A
  obtain ⟨root, left, right, ls, lr, sr, cover, cross, hl, hr, size⟩ :=
    P06_MarkedTreeBalancedSeparator (MarkedIncidence.occurrenceGraph clauses) D A
  have cut : MarkedIncidence.Cut clauses left (D.bags root) right :=
    ⟨ls, lr, sr, cover, cross⟩
  exact ⟨root, left, right, cut, hl, hr, size, MarkedIncidence.split_of_cut cut⟩

#print axioms solution
