-- Prove2me | solution 1 for CrystallineSemistableComparison.Adic.IsSys.finite
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T12:46:14.285953+00:00
-- url     : https://prove2.me/submissions/746fd026-360f-4b44-ab8c-f24a5ec5f882

import Mathlib
import Definitions.hex_24.hex_6e.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_AdicTorsionCup_PowNsmulEqZero
import Theorems.hex_0e.hex_c5.Thm_CrystallineSemistableComparison_Adic_IsSys_mem_span_of

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory
open CrystallineSemistableComparison CrystallineSemistableComparison.Adic
variable {l : ℕ} [Fact l.Prime] {A : ℕ → Type*} [∀ k, AddCommGroup (A k)] [∀ k, Module ℤ_[l] (A k)]
  {ρ : ∀ m n : ℕ, A m →+ A n} {S : Submodule ℤ_[l] (∀ k, A k)}
open CrystallineSemistableComparison.Adic.IsSys
variable (hA : IsSys l A ρ) (hS : ∀ x, x ∈ S ↔ ∀ k, ρ (k + 1) k (x (k + 1)) = x k)
include hA hS
namespace CrystallineSemistableComparison.Adic.IsSys
theorem _root_.solution : Module.Finite ℤ_[l] S := by
  classical
  have := hA.fin 1
  let _ : Fintype (A 1) := Fintype.ofFinite _
  let g : A 1 → ∀ k, A k := fun a => if h : ∃ x ∈ S, x 1 = a then h.choose else 0
  have hg : ∀ a, g a ∈ S := fun a => by
    simp only [g]
    split_ifs with h
    · exact h.choose_spec.1
    · exact S.zero_mem
  have hS' : S = Submodule.span ℤ_[l] (Set.range g) := by
    refine le_antisymm (fun x hx => hA.mem_span_of hS g hg (fun x hx => ⟨g (x 1), Submodule.subset_span ⟨_, rfl⟩, ?_⟩) hx)
      (Submodule.span_le.2 (Set.range_subset_iff.2 hg))
    have h : ∃ y ∈ S, y 1 = x 1 := ⟨x, hx, rfl⟩
    simp only [g, dif_pos h]
    exact h.choose_spec.2.symm
  rw [Module.Finite.iff_fg, hS']
  exact Submodule.fg_span (Set.finite_range g)
end CrystallineSemistableComparison.Adic.IsSys
