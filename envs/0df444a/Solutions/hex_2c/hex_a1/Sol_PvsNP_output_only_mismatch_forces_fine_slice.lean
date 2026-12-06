-- Prove2me | solution 1 for PvsNP.output_only_mismatch_forces_fine_slice
-- status  : ACCEPTED   (prove)
-- author  : @Jie Luo
-- created : 2026-12-05T19:18:57.722135+00:00
-- url     : https://prove2.me/submissions/0766a0af-9969-4f6c-bb63-30af1d1e20ca

import Mathlib

set_option autoImplicit false

namespace PvsNP.ForcedValueSlice

def Permits (claim : Option Bool) (b : Bool) : Prop :=
  claim = none ∨ claim = some b

def Forces (op : Bool → Bool → Bool) (left right : Option Bool) (b : Bool) : Prop :=
  ∀ x y, Permits left x → Permits right y → op x y = b

def equalBit (x y : Bool) : Bool := x == y

theorem and_true_forces (left right : Option Bool) :
    Forces Bool.and left right true → left = some true ∧ right = some true := by
  cases left with
  | none =>
      cases right with
      | none =>
          intro h
          have impossible := h false false (Or.inl rfl) (Or.inl rfl)
          simp at impossible
      | some b =>
          intro h
          have impossible := h false b (Or.inl rfl) (Or.inr rfl)
          simp at impossible
  | some l =>
      cases right with
      | none =>
          intro h
          have impossible := h l false (Or.inr rfl) (Or.inl rfl)
          simp at impossible
      | some r =>
          intro h
          have yes := h l r (Or.inr rfl) (Or.inr rfl)
          cases l <;> cases r <;> simp_all

theorem or_false_forces (left right : Option Bool) :
    Forces Bool.or left right false → left = some false ∧ right = some false := by
  cases left with
  | none =>
      cases right with
      | none =>
          intro h
          have impossible := h true true (Or.inl rfl) (Or.inl rfl)
          simp at impossible
      | some b =>
          intro h
          have impossible := h true b (Or.inl rfl) (Or.inr rfl)
          simp at impossible
  | some l =>
      cases right with
      | none =>
          intro h
          have impossible := h l true (Or.inr rfl) (Or.inl rfl)
          simp at impossible
      | some r =>
          intro h
          have yes := h l r (Or.inr rfl) (Or.inr rfl)
          cases l <;> cases r <;> simp_all

theorem equal_true_forces (left right : Option Bool) :
    Forces equalBit left right true → ∃ b, left = some b ∧ right = some b := by
  cases left with
  | none =>
      cases right with
      | none =>
          intro h
          exact (Bool.noConfusion (h false true (Or.inl rfl) (Or.inl rfl)))
      | some b =>
          intro h
          have mismatch := h (!b) b (Or.inl rfl) (Or.inr rfl)
          cases b <;> simp [equalBit] at mismatch
  | some l =>
      cases right with
      | none =>
          intro h
          have mismatch := h l (!l) (Or.inr rfl) (Or.inl rfl)
          cases l <;> simp [equalBit] at mismatch
      | some r =>
          intro h
          have same : l = r := by simpa [equalBit] using h l r (Or.inr rfl) (Or.inr rfl)
          exact ⟨l, rfl, by rw [same]⟩

theorem xor_false_forces (left right : Option Bool) :
    Forces xor left right false → ∃ b, left = some b ∧ right = some b := by
  intro forced
  apply equal_true_forces
  intro x y leftOK rightOK
  have noMismatch := forced x y leftOK rightOK
  cases x <;> cases y <;> simp_all [equalBit]

/-- Independent choices from distinct cell sets force both observed
coordinates even when each cell retains internal correlations. -/
theorem independent_cell_sets_fix_compared_bits {A B : Type*}
    (left : Set A) (right : Set B) (p : A → Bool) (q : B → Bool) (a : A) (b : B)
    (aIn : a ∈ left) (bIn : b ∈ right)
    (forced : ∀ x ∈ left, ∀ y ∈ right, xor (p x) (q y) = false) :
    (∀ x ∈ left, p x = p a) ∧ (∀ y ∈ right, q y = p a) := by
  have same (v w : Bool) (noMismatch : xor v w = false) : v = w := by
    cases v <;> cases w <;> simp_all
  have original := same _ _ (forced a aIn b bIn)
  exact ⟨fun x xIn => (same _ _ (forced x xIn b bIn)).trans original.symm,
    fun y yIn => (same _ _ (forced a aIn y yIn)).symm⟩

def Valid (op : Bool → Bool → Bool) (claim : ℕ → ℕ → Option Bool) : Prop :=
  ∀ t address b, claim (t + 1) address = some b →
    Forces op (claim t address) (claim t (address + 1)) b

/-- A gate output that forces both neighbors to the same bit propagates that
bit backward to the entire base interval. -/
theorem cone_requires_entire_interval (op : Bool → Bool → Bool) (bit : Bool)
    (forceParents : ∀ l r, Forces op l r bit → l = some bit ∧ r = some bit)
    (claim : ℕ → ℕ → Option Bool) (valid : Valid op claim)
    (t address : ℕ) (target : claim t address = some bit) :
    ∀ offset ≤ t, claim 0 (address + offset) = some bit := by
  induction t generalizing address with
  | zero =>
      intro offset bound
      have zero : offset = 0 := by omega
      simpa [zero] using target
  | succ t previous =>
      obtain ⟨left, right⟩ := forceParents _ _ (valid t address bit target)
      intro offset bound
      by_cases fits : offset ≤ t
      · exact previous address left offset fits
      · have one : address + offset = address + 1 + t := by omega
        rw [one]
        exact previous (address + 1) right t le_rfl

/-- If the base row validates comparisons between independently completed
copy cells, the one final true bit makes both copies fully known throughout
the cone. The fine claim on the left is exactly the hidden payload. -/
theorem one_output_forces_fine_slice (claim : ℕ → ℕ → Option Bool)
    (left right : ℕ → Option Bool) (payload : ℕ → Bool)
    (valid : Valid Bool.and claim)
    (comparison : ∀ j, claim 0 j = some true → Forces equalBit (left j) (right j) true)
    (truthful : ∀ j b, left j = some b → b = payload j)
    (t address : ℕ) (target : claim t address = some true) :
    ∀ offset ≤ t, left (address + offset) = some (payload (address + offset)) ∧
      right (address + offset) = some (payload (address + offset)) := by
  intro offset bound
  have base := cone_requires_entire_interval Bool.and true and_true_forces claim valid t address target offset bound
  obtain ⟨b, l, r⟩ := equal_true_forces _ _ (comparison (address + offset) base)
  have correct := truthful (address + offset) b l
  simpa only [correct] using And.intro l r

/-- A one-bit zero result of a mismatch sweep forces the actual hidden
payload on an entire preceding time slice of two neighboring cells. -/
theorem no_mismatch_forces_fine_slice (claim : ℕ → ℕ → Option Bool)
    (left right : ℕ → Option Bool) (payload : ℕ → Bool)
    (valid : Valid Bool.or claim)
    (comparison : ∀ j, claim 0 j = some false → Forces xor (left j) (right (j + 1)) false)
    (truthful : ∀ j b, left j = some b → b = payload j)
    (t address : ℕ) (target : claim t address = some false) :
    ∀ offset ≤ t, left (address + offset) = some (payload (address + offset)) ∧
      right (address + offset + 1) = some (payload (address + offset)) := by
  intro offset bound
  have base :=
    cone_requires_entire_interval Bool.or false or_false_forces claim valid t address target offset bound
  obtain ⟨b, l, r⟩ := xor_false_forces _ _ (comparison (address + offset) base)
  have correct := truthful (address + offset) b l
  simpa only [correct] using And.intro l r

end PvsNP.ForcedValueSlice


theorem solution (claim : ℕ → ℕ → Option Bool)
    (left right : ℕ → Option Bool) (payload : ℕ → Bool)
    (valid : ∀ t a b, claim (t + 1) a = some b →
      ∀ x y, (claim t a = none ∨ claim t a = some x) →
        (claim t (a + 1) = none ∨ claim t (a + 1) = some y) → (x || y) = b)
    (comparison : ∀ a, claim 0 a = some false →
      ∀ x y, (left a = none ∨ left a = some x) →
        (right (a + 1) = none ∨ right (a + 1) = some y) → xor x y = false)
    (truthful : ∀ a b, left a = some b → b = payload a)
    (t address : ℕ) (target : claim t address = some false) :
    ∀ offset ≤ t, left (address + offset) = some (payload (address + offset)) ∧
      right (address + offset + 1) = some (payload (address + offset)) := by
  exact PvsNP.ForcedValueSlice.no_mismatch_forces_fine_slice
    claim left right payload valid comparison truthful t address target
