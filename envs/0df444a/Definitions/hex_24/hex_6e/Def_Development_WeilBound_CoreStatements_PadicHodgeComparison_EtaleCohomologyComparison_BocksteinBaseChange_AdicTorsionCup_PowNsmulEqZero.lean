-- Prove2me | Definitions.hex_24.hex_6e.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_AdicTorsionCup_PowNsmulEqZero
-- name    : Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_AdicTorsionCup_PowNsmulEqZero
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-27T12:07:04.267503+00:00
-- url     : https://prove2.me/theorems/246edd46-b673-430d-ab28-91e7ec058454
-- title:
--   Pow Nsmul Eq Zero
-- statement:
--   Definitions and structural lemmas for Pow Nsmul Eq Zero, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/BocksteinBaseChange/AdicTorsionCup/PowNsmulEqZero.lean

import Mathlib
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
namespace CrystallineSemistableComparison.Adic
structure IsSys (l : ℕ) [Fact l.Prime] (A : ℕ → Type*) [∀ k, AddCommGroup (A k)] [∀ k, Module ℤ_[l] (A k)]
    (ρ : ∀ m n : ℕ, A m →+ A n) : Prop where
  smul : ∀ k (r : ℤ_[l]) (x : A k), r • x = (PadicInt.toZModPow k r).val • x
  id : ∀ m (x : A m), ρ m m x = x
  trans : ∀ m n p (x : A m), p ≤ n → n ≤ m → ρ n p (ρ m n x) = ρ m p x
  bock : ∀ a b (z : A (a + b)), ρ (a + b) b z = 0 → l ^ a • z = 0 ∧ ∃ w : A a, ρ (a + b) a z = l ^ b • w
  fin : ∀ k, Finite (A k)
def konigF {B : ℕ → Type*} (π : ∀ m n, B m → B n) (hid : ∀ m w, π m m w = w)
    (htr : ∀ m n p w, p ≤ n → n ≤ m → π n p (π m n w) = π m p w)
    (P : ∀ m, B m → Prop) (hP : ∀ m n w, n ≤ m → P m w → P n (π m n w)) : ℕᵒᵖ ⥤ Type _ where
  obj m := {w : B m.unop // P m.unop w}
  map {m n} f := TypeCat.ofHom fun w => ⟨π m.unop n.unop w.1, hP _ _ _ (leOfHom f.unop) w.2⟩
  map_id m := by ext w; exact hid _ _
  map_comp {m n p} f g := by ext w; exact (htr _ _ _ _ (leOfHom g.unop) (leOfHom f.unop)).symm
variable {l : ℕ} [Fact l.Prime] {A : ℕ → Type*} [∀ k, AddCommGroup (A k)] [∀ k, Module ℤ_[l] (A k)]
  {ρ : ∀ m n : ℕ, A m →+ A n} {S : Submodule ℤ_[l] (∀ k, A k)}
namespace IsSys
section Basic
variable (hA : IsSys l A ρ)
include hA
end Basic
variable (hA : IsSys l A ρ) (hS : ∀ x, x ∈ S ↔ ∀ k, ρ (k + 1) k (x (k + 1)) = x k)
include hA hS
end IsSys
end CrystallineSemistableComparison.Adic


