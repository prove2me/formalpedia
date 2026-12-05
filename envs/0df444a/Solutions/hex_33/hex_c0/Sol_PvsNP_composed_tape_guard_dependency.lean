-- Prove2me | solution 1 for PvsNP.composed_tape_guard_dependency
-- status  : ACCEPTED   (prove)
-- author  : @Jie Luo
-- created : 2026-12-05T02:32:42.159239+00:00
-- url     : https://prove2.me/submissions/2059d98a-ff17-41d1-b846-795e2fcc3703

import Mathlib

set_option autoImplicit false

namespace PvsNP.RelationalTapePatches

variable {Cell Symbol : Type*}

abbrev Store (Cell Symbol : Type*) := Cell → Symbol
abbrev Patch (Cell Symbol : Type*) := Cell → Option Symbol

def applyPatch (p : Patch Cell Symbol) (s : Store Cell Symbol) : Store Cell Symbol :=
  fun i => (p i).getD (s i)

/-- A later write takes precedence, including an explicit write of the blank
symbol when the symbol type already includes a blank. -/
def overlay (earlier later : Patch Cell Symbol) : Patch Cell Symbol :=
  fun i => (later i).or (earlier i)

theorem apply_overlay (earlier later : Patch Cell Symbol) (s : Store Cell Symbol) :
    applyPatch (overlay earlier later) s = applyPatch later (applyPatch earlier s) := by
  funext i
  cases h : later i <;> simp [applyPatch, overlay, h]

structure Summary (Cell Symbol : Type*) where
  allowed : Store Cell Symbol → Prop
  writes : Patch Cell Symbol

def compose (first second : Summary Cell Symbol) : Summary Cell Symbol where
  allowed s := first.allowed s ∧ second.allowed (applyPatch first.writes s)
  writes := overlay first.writes second.writes

def Realizes (summary : Summary Cell Symbol) (s t : Store Cell Symbol) : Prop :=
  summary.allowed s ∧ t = applyPatch summary.writes s

theorem realizes_compose (first second : Summary Cell Symbol) (s t : Store Cell Symbol) :
    Realizes (compose first second) s t ↔
      ∃ u, Realizes first s u ∧ Realizes second u t := by
  simp only [Realizes, compose, apply_overlay]
  constructor
  · rintro ⟨⟨first_ok, second_ok⟩, final⟩
    exact ⟨_, ⟨first_ok, rfl⟩, ⟨second_ok, final⟩⟩
  · rintro ⟨u, ⟨first_ok, rfl⟩, second_ok, final⟩
    exact ⟨⟨first_ok, second_ok⟩, final⟩

def DependsOn (test : Store Cell Symbol → Prop) (cells : Set Cell) : Prop :=
  ∀ ⦃s t : Store Cell Symbol⦄, Set.EqOn s t cells → (test s ↔ test t)

theorem patch_agrees_on (p : Patch Cell Symbol) {s t : Store Cell Symbol} {cells : Set Cell}
    (agree : Set.EqOn s t {i | i ∈ cells ∧ p i = none}) :
    Set.EqOn (applyPatch p s) (applyPatch p t) cells := by
  intro i hi
  cases h : p i with
  | none => simpa [applyPatch, h] using agree (show i ∈ {j | j ∈ cells ∧ p j = none} from ⟨hi, h⟩)
  | some value => simp [applyPatch, h]

theorem compose_depends_on_live_cells (first second : Summary Cell Symbol)
    (left right : Set Cell) (hleft : DependsOn first.allowed left)
    (hright : DependsOn second.allowed right) :
    DependsOn (compose first second).allowed (left ∪ {i | i ∈ right ∧ first.writes i = none}) := by
  intro s t agree
  have a := hleft (fun i hi => agree (Or.inl hi))
  have b := hright (patch_agrees_on first.writes (fun i hi => agree (Or.inr hi)))
  exact and_congr a b

/-- A guard of fixed arity can substitute earlier writes without adding any new
tuple coordinates. The only live keys are the unwritten members of the tuple. -/
theorem fixed_arity_after_patch {Slots : Type*} (keys : Slots → Cell)
    (test : (Slots → Symbol) → Prop) (p : Patch Cell Symbol) :
    DependsOn (fun s => test (fun j => applyPatch p s (keys j)))
      {i | i ∈ Set.range keys ∧ p i = none} := by
  intro s t agree
  have patched := patch_agrees_on p agree
  have same : (fun j => applyPatch p s (keys j)) = (fun j => applyPatch p t (keys j)) := by
    funext j
    exact patched (show keys j ∈ Set.range keys from ⟨j, rfl⟩)
  change test (fun j => applyPatch p s (keys j)) ↔ test (fun j => applyPatch p t (keys j))
  rw [same]

end PvsNP.RelationalTapePatches

theorem solution {Cell Symbol : Type} (G H : (Cell → Symbol) → Prop)
    (patch : Cell → Option Symbol) (left right : Set Cell)
    (g_dep : ∀ ⦃s t : Cell → Symbol⦄, Set.EqOn s t left → (G s ↔ G t))
    (h_dep : ∀ ⦃s t : Cell → Symbol⦄, Set.EqOn s t right → (H s ↔ H t))
    (s t : Cell → Symbol)
    (agree : Set.EqOn s t (left ∪ {i | i ∈ right ∧ patch i = none})) :
    (G s ∧ H (fun i => (patch i).getD (s i))) ↔
      (G t ∧ H (fun i => (patch i).getD (t i))) := by
  exact PvsNP.RelationalTapePatches.compose_depends_on_live_cells
    ⟨G, patch⟩ ⟨H, fun _ => none⟩ left right g_dep h_dep agree
