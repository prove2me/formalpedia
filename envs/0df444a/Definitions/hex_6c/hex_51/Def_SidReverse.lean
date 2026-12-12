-- Prove2me | Definitions.hex_6c.hex_51.Def_SidReverse
-- name    : SidReverse
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-12T16:07:53.670185+00:00
-- url     : https://prove2.me/theorems/6c5101cc-4af1-5970-80fa-653fe945b8b8
-- title:
--   Sidorenko residual module Reverse
-- statement:
--   Module `Reverse` of the Sidorenko residual certificate (35-vertex example, rank budget and ordering), published as supporting definitions for the placed-residual theorems. Source mvp593/math sidorenko, retargeted to Lean v4.33.1.
-- source:
--   mvp593/math sidorenko/Sidorenko/Reverse.lean (Apache-2.0).

/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Definitions.hex_27.hex_9c.Def_SidGraph

namespace Sidorenko

/-- Original five types; the names for single defects specify their new endpoint. -/
inductive Kind where
  | global | quiet | left | right | both
  deriving DecidableEq

structure Step where
  edge : Pair
  kind : Kind

namespace Kind

def g : Kind → Nat
  | .global => 1
  | _ => 0

def l₁ : Kind → Nat
  | .global | .left | .both => 1
  | _ => 0

def l₂ : Kind → Nat
  | .global | .right | .both => 1
  | _ => 0

def quietBit : Kind → Nat
  | .quiet => 1
  | _ => 0

def singleBit : Kind → Nat
  | .left | .right => 1
  | _ => 0

def bothBit : Kind → Nat
  | .both => 1
  | _ => 0

def nondef : Kind → Bool
  | .global | .quiet => true
  | _ => false

theorem partition (k : Kind) : g k + quietBit k + singleBit k + bothBit k = 1 := by
  cases k <;> rfl

end Kind

def own (e f : Pair) : Nat := if e = f then 1 else 0

def incident (a : Point) (e : Pair) : Nat := if touches a e then 1 else 0

/-- Outgoing weight to a later nondefective step, from the rank lemma. -/
def weight (y x : Step) : Nat :=
  if x.kind.nondef then
    match y.kind with
    | .global => own y.edge x.edge
    | .quiet => 0
    | .left => incident y.edge.1 x.edge
    | .right => incident y.edge.2 x.edge
    | .both => incident y.edge.1 x.edge + incident y.edge.2 x.edge
  else 0

def localAt (y : Step) (a : Point) : Nat :=
  (if a = y.edge.1 then y.kind.l₁ else 0) +
    (if a = y.edge.2 then y.kind.l₂ else 0)

def localCharge (y : Step) (e : Pair) : Nat :=
  localAt y e.1 + localAt y e.2

def globalUnionCharge (y : Step) (e : Pair) : Nat :=
  if touches e.1 y.edge || touches e.2 y.edge then y.kind.g else 0

private theorem overlap_bound {e f : Pair} (he : e.1 < e.2) (hf : f.1 < f.2) :
    incident e.1 f + incident e.2 f ≤ 1 + own e f := by
  obtain ⟨a,b⟩ := e
  obtain ⟨c,d⟩ := f
  change a.val < b.val at he
  change c.val < d.val at hf
  by_cases h₁ : a = c <;> by_cases h₂ : a = d <;>
    by_cases h₃ : b = c <;> by_cases h₄ : b = d <;>
    simp [incident, touches, own, Prod.mk.injEq, h₁, h₂, h₃, h₄] <;>
    subst_vars <;> exfalso <;>
      first | exact (Nat.lt_irrefl _ he) | exact (Nat.lt_irrefl _ hf) |
        exact (Nat.lt_asymm he hf)

theorem incident_endpoint_count (a : Point) (e : Pair) (he : e.1 ≠ e.2) :
    (if a = e.1 then 1 else 0) + (if a = e.2 then 1 else 0) = incident a e := by
  by_cases h₁ : a = e.1
  · by_cases h₂ : a = e.2
    · exact False.elim (he (h₁.symm.trans h₂))
    · have hne : e.1 ≠ e.2 := fun h => h₂ (h₁.trans h)
      simp [incident, touches, h₁, h₂, hne]
  · by_cases h₂ : a = e.2
    · have hne : e.2 ≠ e.1 := fun h => h₁ (h₂.trans h)
      simp [incident, touches, h₁, h₂, hne]
    · simp [incident, touches, h₁, h₂]

theorem localCharge_formula {y x : Step}
    (hy : y.edge.1 < y.edge.2) (hx : x.edge.1 < x.edge.2) :
    localCharge y x.edge =
      match y.kind with
      | .global => incident x.edge.1 y.edge + incident x.edge.2 y.edge
      | .quiet => 0
      | .left => incident y.edge.1 x.edge
      | .right => incident y.edge.2 x.edge
      | .both => incident y.edge.1 x.edge + incident y.edge.2 x.edge := by
  have hys : y.edge.1 ≠ y.edge.2 := by
    intro h
    change y.edge.1.val < y.edge.2.val at hy
    rw [h] at hy
    exact Nat.lt_irrefl _ hy
  have hxs : x.edge.1 ≠ x.edge.2 := by
    intro h
    change x.edge.1.val < x.edge.2.val at hx
    rw [h] at hx
    exact Nat.lt_irrefl _ hx
  have h₁ := incident_endpoint_count x.edge.1 y.edge hys
  have h₂ := incident_endpoint_count x.edge.2 y.edge hys
  have h₃ : (if x.edge.1 = y.edge.1 then 1 else 0) +
      (if x.edge.2 = y.edge.1 then 1 else 0) = incident y.edge.1 x.edge := by
    have h₃₁ : (if x.edge.1 = y.edge.1 then 1 else 0) =
        (if y.edge.1 = x.edge.1 then 1 else 0) := by
      by_cases h : x.edge.1 = y.edge.1
      · simp [h]
      · have h' : ¬ y.edge.1 = x.edge.1 := fun hh => h hh.symm
        simp [h, h']
    have h₃₂ : (if x.edge.2 = y.edge.1 then 1 else 0) =
        (if y.edge.1 = x.edge.2 then 1 else 0) := by
      by_cases h : x.edge.2 = y.edge.1
      · simp [h]
      · have h' : ¬ y.edge.1 = x.edge.2 := fun hh => h hh.symm
        simp [h, h']
    calc
      _ = (if y.edge.1 = x.edge.1 then 1 else 0) +
          (if y.edge.1 = x.edge.2 then 1 else 0) := by rw [h₃₁, h₃₂]
      _ = incident y.edge.1 x.edge := incident_endpoint_count y.edge.1 x.edge hxs
  have h₄ : (if x.edge.1 = y.edge.2 then 1 else 0) +
      (if x.edge.2 = y.edge.2 then 1 else 0) = incident y.edge.2 x.edge := by
    have h₄₁ : (if x.edge.1 = y.edge.2 then 1 else 0) =
        (if y.edge.2 = x.edge.1 then 1 else 0) := by
      by_cases h : x.edge.1 = y.edge.2
      · simp [h]
      · have h' : ¬ y.edge.2 = x.edge.1 := fun hh => h hh.symm
        simp [h, h']
    have h₄₂ : (if x.edge.2 = y.edge.2 then 1 else 0) =
        (if y.edge.2 = x.edge.2 then 1 else 0) := by
      by_cases h : x.edge.2 = y.edge.2
      · simp [h]
      · have h' : ¬ y.edge.2 = x.edge.2 := fun hh => h hh.symm
        simp [h, h']
    calc
      _ = (if y.edge.2 = x.edge.1 then 1 else 0) +
          (if y.edge.2 = x.edge.2 then 1 else 0) := by rw [h₄₁, h₄₂]
      _ = incident y.edge.2 x.edge := incident_endpoint_count y.edge.2 x.edge hxs
  cases h : y.kind
  · simp [localCharge, localAt, h, Kind.l₁, Kind.l₂]
    rw [h₁, h₂]
  · simp [localCharge, localAt, h, Kind.l₁, Kind.l₂]
  · simp [localCharge, localAt, h, Kind.l₁, Kind.l₂]
    rw [h₃]
  · simp [localCharge, localAt, h, Kind.l₁, Kind.l₂]
    rw [h₄]
  · simp [localCharge, localAt, h, Kind.l₁, Kind.l₂]
    omega

theorem localCharge_le_weight_add_global {y x : Step}
    (hy : y.edge.1 < y.edge.2) (hx : x.edge.1 < x.edge.2)
    (hn : x.kind.nondef = true) :
    localCharge y x.edge ≤ weight y x + globalUnionCharge y x.edge := by
  cases y with
  | mk ye yk =>
    cases yk
    · have hov := overlap_bound hx hy
      have hov' : incident x.edge.1 ye + incident x.edge.2 ye ≤
          1 + own ye x.edge := by simpa [own, eq_comm] using hov
      rw [localCharge_formula hy hx]
      dsimp at ⊢
      simp only [weight, globalUnionCharge, Kind.g, hn] at ⊢
      change incident x.edge.1 ye + incident x.edge.2 ye ≤
        own ye x.edge + (if touches x.edge.1 ye || touches x.edge.2 ye then 1 else 0)
      by_cases h₁ : touches x.edge.1 ye
      · by_cases h₂ : touches x.edge.2 ye
        · simp [incident, h₁, h₂] at hov' ⊢
          omega
        · simp [incident, h₁, h₂] at hov' ⊢
      · by_cases h₂ : touches x.edge.2 ye
        · simp [incident, h₁, h₂] at hov' ⊢
        · simp [incident, h₁, h₂] at hov' ⊢
    · rw [localCharge_formula hy hx]
      simp [weight, globalUnionCharge, Kind.g, hn]
    · rw [localCharge_formula hy hx]
      simp [weight, globalUnionCharge, Kind.g, hn]
    · rw [localCharge_formula hy hx]
      simp [weight, globalUnionCharge, Kind.g, hn]
    · rw [localCharge_formula hy hx]
      simp [weight, globalUnionCharge, Kind.g, hn]

def eligibleOwn (y x : Step) : Nat := if x.kind.nondef then own y.edge x.edge else 0

theorem global_weight_eq_eligibleOwn {y x : Step} (hy : y.kind = .global) :
    weight y x = eligibleOwn y x := by
  cases x.kind <;> simp [weight, eligibleOwn, Kind.nondef, hy] <;> rfl

theorem both_weight_bound {y x : Step} (hy : y.kind = .both)
    (he : y.edge.1 < y.edge.2) (hf : x.edge.1 < x.edge.2) :
    weight y x ≤ x.kind.g + x.kind.quietBit + eligibleOwn y x := by
  have hab := overlap_bound he hf
  cases hx : x.kind <;>
    simp [weight, hy, hx, eligibleOwn, Kind.nondef, Kind.g, Kind.quietBit] <;> omega

theorem left_weight_bound {y x : Step} (hy : y.kind = .left) :
    weight y x ≤ incident y.edge.1 x.edge := by
  simp [weight, hy]
  split <;> omega

theorem right_weight_bound {y x : Step} (hy : y.kind = .right) :
    weight y x ≤ incident y.edge.2 x.edge := by
  simp [weight, hy]
  split <;> omega

theorem map_sum_le {α : Type*} (xs : List α) (f g : α → Nat)
    (h : ∀ x ∈ xs, f x ≤ g x) : (xs.map f).sum ≤ (xs.map g).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    exact Nat.add_le_add (h x (by simp)) (ih fun z hz => h z (by simp [hz]))

theorem map_sum_add {α : Type*} (xs : List α) (f g : α → Nat) :
    (xs.map fun x => f x + g x).sum = (xs.map f).sum + (xs.map g).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [ih]; omega

/-- `w` is the prefix rank and `k` the final rank.  The rank of the current
step does not increase, so `k = w +` the number of later global increments. -/
theorem reverse_both {y : Step} (hy : y.kind = .both) (he : y.edge.1 < y.edge.2)
    (later : List Step) (hf : ∀ x ∈ later, x.edge.1 < x.edge.2) (w k n₀ ε : Nat)
    (hk : w + (later.map fun x => x.kind.g).sum = k)
    (hn : (later.map fun x => x.kind.quietBit).sum ≤ n₀)
    (ho : (later.map (eligibleOwn y)).sum ≤ ε) :
    w + (later.map (weight y)).sum ≤ k + n₀ + ε := by
  have hb := map_sum_le later (weight y) (fun x => x.kind.g + x.kind.quietBit + eligibleOwn y x)
    (fun x hx => both_weight_bound hy he (hf x hx))
  rw [map_sum_add, map_sum_add] at hb
  omega

/-- A single defect new at `a` may charge at most one per later slot at `a`.
The current slot is not used by either the prefix rank or the later charges. -/
theorem reverse_single {y : Step} {a : Point}
    (hy : (y.kind = .left ∧ a = y.edge.1) ∨ (y.kind = .right ∧ a = y.edge.2))
    (later : List Step) (vNew vOld earlier capNew capOld : Nat)
    (hv : vNew ≤ earlier) (hold : vOld + 1 ≤ capOld)
    (hcap : earlier + 1 + (later.map fun x => incident a x.edge).sum ≤ capNew) :
    vNew + vOld + (later.map (weight y)).sum + 2 ≤ capNew + capOld := by
  have hb := map_sum_le later (weight y) (fun x => incident a x.edge) (fun x _ => by
    rcases hy with ⟨ht,rfl⟩ | ⟨ht,rfl⟩
    · exact left_weight_bound ht
    · exact right_weight_bound ht)
  omega

/-- The only extra unit in the double-defect reverse calculation is a
nondefective partner on the same pair. The active pair charge pays that extra
unit. With two double defects it instead saves one full unit. -/
theorem own_pair_budget (u w : Kind) :
    (if u = .global ∧ w.nondef then 1 else 0 : Nat) +
      (if u = .both ∧ w.nondef then 1 else 0 : Nat) +
      (if u = .both ∧ w = .both then 1 else 0 : Nat) ≤ 1 := by
  cases u <;> cases w <;> decide

theorem single_budget {y : Step} (he : y.edge ∈ allowed)
    (later : List Step) (vNew vOld earlier : Nat) {a b : Point}
    (hab : (y.kind = .left ∧ a = y.edge.1 ∧ b = y.edge.2) ∨
      (y.kind = .right ∧ a = y.edge.2 ∧ b = y.edge.1))
    (hv : vNew ≤ earlier) (hold : vOld + 1 ≤ 2 * degree b)
    (hcap : earlier + 1 + (later.map fun x => incident a x.edge).sum ≤ 2 * degree a) :
    vNew + vOld + (later.map (weight y)).sum ≤ 23 := by
  have hkind : (y.kind = .left ∧ a = y.edge.1) ∨ (y.kind = .right ∧ a = y.edge.2) := by
    rcases hab with h | h
    · exact Or.inl ⟨h.1,h.2.1⟩
    · exact Or.inr ⟨h.1,h.2.1⟩
  have h := reverse_single hkind later vNew vOld earlier _ _ hv hold hcap
  have hdeg : 2 * degree y.edge.1 + 2 * degree y.edge.2 - 1 ≤ 23 := by
    have hp := List.all_eq_true.mp edge_caps y.edge he
    exact of_decide_eq_true (Bool.and_eq_true_iff.mp hp).2
  rcases hab with ⟨_,rfl,rfl⟩ | ⟨_,rfl,rfl⟩ <;> omega

end Sidorenko
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/


