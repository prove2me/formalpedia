-- Prove2me | Definitions.hex_39.hex_14.Def_Formalism_WindowSums_StatementRelay
-- name    : Formalism_WindowSums_StatementRelay
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-27T17:08:36.13066+00:00
-- url     : https://prove2.me/theorems/391455b5-5086-4568-ba81-aab6ce67fd3f
-- title:
--   Statement Relay
-- statement:
--   Definitions and structural lemmas for Statement Relay, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WindowSums/StatementRelay.lean

import Definitions.hex_89.hex_a1.Def_Formalism_WachModuleLifts_StatementW
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.WindowSums
open Formalism.CL.W
def PM {p : ℕ} [Fact p.Prime] {A : Type} [CommRing A] [Algebra ℤ_[p] A] {B : Base p A} {η : ℕ}
    {D : Type} [AddCommGroup D] [Module A D] [Module ℤ_[p] D] [IsScalarTower ℤ_[p] A D]
    (W : WachMod B η D) (M : ℕ) : Set D :=
  {x | ∃ n ∈ W.N, x = B.π₀ ^ M • n}
def RelayExists : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (A : Type) [CommRing A] [Algebra ℤ_[p] A] (B : Base p A) (η : ℕ)
    (D : Type) [AddCommGroup D] [Module A D] [Module ℤ_[p] D] [IsScalarTower ℤ_[p] A D]
    (W : WachMod B η D) (M : ℕ),
    Set.BijOn (fun x => x - W.φ x) (PM W M) (PM W M) →
    ∀ y : D, W.γ y - y ∈ PM W M →
      ∃ z ∈ PM W M, W.d1 y z = 0 ∧ ∀ z' ∈ PM W M, W.d1 y z' = 0 → z' = z
def RelayWD : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (A : Type) [CommRing A] [Algebra ℤ_[p] A] (B : Base p A) (η : ℕ)
    (D : Type) [AddCommGroup D] [Module A D] [Module ℤ_[p] D] [IsScalarTower ℤ_[p] A D]
    (W : WachMod B η D) (M : ℕ),
    Set.BijOn (fun x => x - W.φ x) (PM W M) (PM W M) →
    (∀ x ∈ PM W M, W.γ x ∈ PM W M) →
    ∀ y y' z z' : D, y' - y ∈ PM W M → z ∈ PM W M → z' ∈ PM W M →
      W.d1 y z = 0 → W.d1 y' z' = 0 →
      ∃ x ∈ PM W M, y' - y = W.φ x - x ∧ z' - z = W.γ x - x
def RelayFun : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (A : Type) [CommRing A] [Algebra ℤ_[p] A] (B : Base p A) (η : ℕ)
    (D D' : Type) [AddCommGroup D] [Module A D] [Module ℤ_[p] D] [IsScalarTower ℤ_[p] A D]
    [AddCommGroup D'] [Module A D'] [Module ℤ_[p] D'] [IsScalarTower ℤ_[p] A D']
    (W : WachMod B η D) (W' : WachMod B η D') (f : Hom W W') (M : ℕ),
    Set.BijOn (fun x => x - W'.φ x) (PM W' M) (PM W' M) →
    ∀ y z : D, z ∈ PM W M → W.d1 y z = 0 →
      f.f z ∈ PM W' M ∧ W'.d1 (f.f y) (f.f z) = 0 ∧
      ∀ z' ∈ PM W' M, W'.d1 (f.f y) z' = 0 → z' = f.f z
end Formalism.WindowSums


