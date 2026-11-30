-- Prove2me | solution 1 for CrystallineSemistableComparison.Adic.IsSys.cyclic
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T00:29:04.365087+00:00
-- url     : https://prove2.me/submissions/e06c5632-3f2e-4d6c-925c-a5b140c71d01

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
theorem _root_.solution (h1 : ∃ g : A 1, ∀ x : A 1, ∃ n : ℤ, x = n • g) : ∃ g ∈ S, ∀ x ∈ S, ∃ c : ℤ_[l], x = c • g := by
  obtain ⟨g0, hg0⟩ := h1
  have : IsAddCyclic (A 1) := ⟨⟨g0, fun x => let ⟨n, hn⟩ := hg0 x; ⟨n, hn.symm⟩⟩⟩
  let φ : S →+ A 1 := { toFun := fun x => x.1 1, map_zero' := rfl, map_add' := fun _ _ => rfl }
  obtain ⟨⟨_, x0, rfl⟩, hgen⟩ := IsAddCyclic.exists_generator (α := φ.range)
  refine ⟨x0.1, x0.2, fun x hx => ?_⟩
  have key := hA.mem_span_of hS (I := Unit) (fun _ => x0.1) (fun _ => x0.2) (fun y hy => ?_) hx
  · rw [Set.range_const, Submodule.mem_span_singleton] at key
    obtain ⟨c, hc⟩ := key
    exact ⟨c, hc.symm⟩
  · obtain ⟨n, hn⟩ := AddSubgroup.mem_zmultiples_iff.1 (hgen ⟨φ ⟨y, hy⟩, ⟨y, hy⟩, rfl⟩)
    refine ⟨(n : ℤ_[l]) • x0.1, Submodule.smul_mem _ _ (Submodule.subset_span ⟨(), rfl⟩), ?_⟩
    have e := congrArg Subtype.val hn
    rw [Pi.smul_apply, Int.cast_smul_eq_zsmul]
    exact e.symm
end CrystallineSemistableComparison.Adic.IsSys
