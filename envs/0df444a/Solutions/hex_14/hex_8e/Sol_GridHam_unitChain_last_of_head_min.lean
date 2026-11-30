-- Prove2me | solution 1 for GridHam.unitChain_last_of_head_min
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-22T22:16:51.343431+00:00
-- url     : https://prove2.me/submissions/047fda10-09a0-4533-8357-ba2f93293936

module
public import Definitions.hex_58.hex_14.Def_GridHam_Coloring
public import Definitions.hex_86.hex_75.Def_GridHam_Forbidden

set_option autoImplicit true
@[expose] public section
public section
open GridHam
namespace GridHam
theorem _root_.solution :
    ∀ (rest : List ℕ) (a k : ℕ), (a :: rest).Nodup → unitStepChain (a :: rest) = true →
      (∀ y, y ∈ a :: rest ↔ k ≤ y ∧ y ≤ k + rest.length) → a = k →
      (a :: rest).getLast? = some (k + rest.length) := by
  intro rest
  induction rest with
  | nil =>
    intro a k _ _ _ hak
    rw [hak]
    rfl
  | cons b rest' ih =>
    intro a k hnd hch hcov hak
    have hc' : (unitStepB a b && unitStepChain (b :: rest')) = true := by
      simpa [unitStepChain] using hch
    simp at hc'
    obtain ⟨hstepB, hcl⟩ := hc'
    have hstep : a + 1 = b ∨ b + 1 = a := by
      unfold unitStepB at hstepB
      by_contra hcon
      simp [hcon] at hstepB
    obtain ⟨hanot, hndt⟩ := List.nodup_cons.mp hnd
    have hl : (b :: rest').length = rest'.length + 1 := rfl
    have hbr := (hcov b).mp (by simp)
    have hbk : b = k + 1 := by rcases hstep with h | h <;> omega
    have hcov' : ∀ y, y ∈ b :: rest' ↔ k + 1 ≤ y ∧ y ≤ k + 1 + rest'.length := by
      intro y
      constructor
      · intro hy
        have h1 := (hcov y).mp (List.mem_cons.mpr (Or.inr hy))
        have h2 : y ≠ a := by
          intro hya
          rw [hya] at hy
          exact hanot hy
        exact ⟨by omega, by omega⟩
      · intro hy
        have h1 := (hcov y).mpr ⟨by omega, by omega⟩
        rcases List.mem_cons.mp h1 with h | h
        · exfalso; omega
        · exact h
    have hgl : (a :: b :: rest').getLast? = (b :: rest').getLast? := rfl
    rw [hgl, ih b (k + 1) hndt hcl hcov' hbk, hl]
    have heq : k + 1 + rest'.length = k + (rest'.length + 1) := by omega
    rw [heq]
end GridHam
