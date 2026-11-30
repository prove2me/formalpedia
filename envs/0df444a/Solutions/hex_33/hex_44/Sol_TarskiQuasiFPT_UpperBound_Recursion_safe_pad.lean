-- Prove2me | solution 1 for TarskiQuasiFPT.UpperBound.Recursion.safe_pad
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T14:15:23.394055+00:00
-- url     : https://prove2.me/submissions/c6bd860f-b875-4c71-ac19-14a5ca392e70

import Mathlib
import Definitions.hex_ae.hex_fb.Def_QAlgorithms_Defs_Classical
import Definitions.hex_e3.hex_d6.Def_TarskiQuasiFPT_UpperBound_Grid
import Definitions.hex_ae.hex_3f.Def_TarskiQuasiFPT_UpperBound_QueryComplexity
import Definitions.hex_8a.hex_5e.Def_TarskiQuasiFPT_UpperBound_QueryAnswerSets

set_option autoImplicit false

open QAlgorithms

namespace TarskiQuasiFPT.UpperBound
namespace D1

/-! ## Decision-tree combinators -/

def dsim {ι ι' κ κ' α α' : Type*} (φ : ι' → ι) (ψ : ι' → κ → κ') (ω : α' → α) :
    DecisionTree ι' κ' α' → DecisionTree ι κ α
  | .leaf a => .leaf (ω a)
  | .node i next => .node (φ i) (fun r => dsim φ ψ ω (next (ψ i r)))

theorem dsim_eval {ι ι' κ κ' α α' : Type*} (φ : ι' → ι) (ψ : ι' → κ → κ') (ω : α' → α)
    (T : DecisionTree ι' κ' α') (f : ι → κ) :
    (dsim φ ψ ω T).eval f = ω (T.eval (fun z => ψ z (f (φ z)))) := by
  induction T with
  | leaf a => rfl
  | node i next ih => simp only [dsim, DecisionTree.eval]; exact ih _

theorem dsim_queries {ι ι' κ κ' α α' : Type*} (φ : ι' → ι) (ψ : ι' → κ → κ') (ω : α' → α)
    (T : DecisionTree ι' κ' α') (f : ι → κ) :
    (dsim φ ψ ω T).queries f = T.queries (fun z => ψ z (f (φ z))) := by
  induction T with
  | leaf a => rfl
  | node i next ih => simp only [dsim, DecisionTree.queries]; rw [ih]

def dbind {ι κ α β : Type*} (k : α → DecisionTree ι κ β) :
    DecisionTree ι κ α → DecisionTree ι κ β
  | .leaf a => k a
  | .node i next => .node i (fun r => dbind k (next r))

theorem dbind_eval {ι κ α β : Type*} (k : α → DecisionTree ι κ β) (T : DecisionTree ι κ α)
    (f : ι → κ) : (dbind k T).eval f = (k (T.eval f)).eval f := by
  induction T with
  | leaf a => rfl
  | node i next ih => simp only [dbind, DecisionTree.eval]; exact ih _

theorem dbind_queries {ι κ α β : Type*} (k : α → DecisionTree ι κ β) (T : DecisionTree ι κ α)
    (f : ι → κ) : (dbind k T).queries f = T.queries f + (k (T.eval f)).queries f := by
  induction T with
  | leaf a => simp [dbind, DecisionTree.queries, DecisionTree.eval]
  | node i next ih =>
    simp only [dbind, DecisionTree.queries, DecisionTree.eval]; rw [ih]; omega

theorem label_le_iff (a b : Label) : a ≤ b ↔ (a = Label.neg ∨ b = Label.pos) := by
  cases a <;> cases b <;> decide

/-! ## Padding -/

section Pad
variable {n d m : ℕ}

def restr (hdm : d ≤ m) (x : Point n m) : Point n d := fun i => x (Fin.castLE hdm i)

def pad (a : Fin n) (z : Point n d) : Point n m :=
  fun i => if h : (i : ℕ) < d then z ⟨i, h⟩ else a

theorem pad_castLE (hdm : d ≤ m) (a : Fin n) (z : Point n d) (i : Fin d) :
    (pad a z : Point n m) (Fin.castLE hdm i) = z i := by
  simp [pad, i.isLt]

theorem restr_pad (hdm : d ≤ m) (a : Fin n) (z : Point n d) :
    restr hdm (pad a z : Point n m) = z := by
  funext i; exact pad_castLE hdm a z i

theorem restr_mono (hdm : d ≤ m) {x y : Point n m} (h : x ≤ y) : restr hdm x ≤ restr hdm y :=
  fun i => h _

theorem pad_mono (a : Fin n) {z z' : Point n d} (h : z ≤ z') :
    (pad a z : Point n m) ≤ pad a z' := by
  intro i; simp only [pad]; split_ifs
  · exact h _
  · exact le_rfl

def padF (hdm : d ≤ m) (a : Fin n) (g : Point n d → Point n d × Label) :
    Point n m → Point n m × Label :=
  fun x => (pad a (g (restr hdm x)).1, (g (restr hdm x)).2)

theorem padF_safe (hdm : d ≤ m) (a : Fin n) (g : Point n d → Point n d × Label)
    (hg : IsSafe g) : IsSafe (padF hdm a g) := by
  constructor
  · intro x y hxy
    have := hg.1 (restr_mono hdm hxy)
    exact ⟨pad_mono a this.1, this.2⟩
  · intro s
    let s' : Slice n d := fun i => s (Fin.castLE hdm i)
    obtain ⟨z, ⟨hz1, hz2⟩, hzu⟩ := hg.2 s'
    let x : Point n m := fun i => if h : (i : ℕ) < d then z ⟨i, h⟩ else (s i).getD a
    have hrx : restr hdm x = z := by
      funext i; simp [x, restr, i.isLt]
    refine ⟨x, ⟨?_, ?_⟩, ?_⟩
    · intro i b hb
      simp only [x]
      split_ifs with h
      · exact hz1 ⟨i, h⟩ b (by simpa [s'] using hb)
      · simp [hb]
    · intro i hi
      simp only [padF, hrx]
      simp only [pad, x]
      split_ifs with h
      · exact hz2 ⟨i, h⟩ (by simpa [s'] using hi)
      · simp [hi]
    · rintro x' ⟨h1, h2⟩
      have hr : restr hdm x' = z := by
        refine hzu _ ⟨fun i b hb => h1 _ b hb, fun i hi => ?_⟩
        have := h2 (Fin.castLE hdm i) hi
        simp only [padF, pad_castLE] at this
        exact this
      funext i
      by_cases h : (i : ℕ) < d
      · have : x' i = restr hdm x' ⟨i, h⟩ := rfl
        rw [this, hr]; simp [x, h]
      · cases hs : s i with
        | none =>
          have := h2 i hs
          simp only [padF, pad, h, dite_false] at this
          simp [x, h, hs, this]
        | some b =>
          simp [x, h, hs, h1 i b hs]

theorem padF_sol (hdm : d ≤ m) (a : Fin n) (g : Point n d → Point n d × Label)
    (x : Point n m) (hx : IsSolution (padF hdm a g) x) : IsSolution g (restr hdm x) := by
  rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · left
    refine ⟨?_, h2⟩
    have := restr_mono hdm h1
    simp only [padF, restr_pad] at this
    exact this
  · right
    refine ⟨?_, h2⟩
    have := restr_mono hdm h1
    simp only [padF, restr_pad] at this
    exact this

theorem safe_pad' (hd : 1 ≤ d) (hdm : d ≤ m) (B : ℕ)
    (hU : ∃ U : DecisionTree (Point n m) (Point n m × Label) (Point n m),
      ∀ g : Point n m → Point n m × Label, IsSafe g → IsSolution g (U.eval g) ∧ U.queries g ≤ B) :
    ∃ U : DecisionTree (Point n d) (Point n d × Label) (Point n d),
      ∀ g : Point n d → Point n d × Label, IsSafe g → IsSolution g (U.eval g) ∧ U.queries g ≤ B := by
  obtain ⟨U, hU⟩ := hU
  have ha : Nonempty (Fin n) := by
    cases U with
    | leaf p => exact ⟨p ⟨0, by omega⟩⟩
    | node p _ => exact ⟨p ⟨0, by omega⟩⟩
  obtain ⟨a⟩ := ha
  refine ⟨dsim (restr hdm) (fun _ r => ((pad a r.1 : Point n m), r.2)) (restr hdm) U,
    fun g hg => ?_⟩
  have h := hU (padF hdm a g) (padF_safe hdm a g hg)
  rw [dsim_eval, dsim_queries]
  exact ⟨padF_sol hdm a g _ h.1, h.2⟩

end Pad

end D1
end TarskiQuasiFPT.UpperBound

open TarskiQuasiFPT.UpperBound in
theorem solution {n d m : ℕ} (hd : 1 ≤ d) (hdm : d ≤ m) (B : ℕ)
    (hU : ∃ U : DecisionTree (Point n m) (Point n m × Label) (Point n m),
      ∀ g : Point n m → Point n m × Label, IsSafe g → IsSolution g (U.eval g) ∧ U.queries g ≤ B) :
    ∃ U : DecisionTree (Point n d) (Point n d × Label) (Point n d),
      ∀ g : Point n d → Point n d × Label, IsSafe g → IsSolution g (U.eval g) ∧ U.queries g ≤ B :=
  D1.safe_pad' hd hdm B hU
