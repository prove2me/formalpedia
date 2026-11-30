-- Prove2me | Definitions.hex_22.hex_a3.Def_Development_EtaleCohomology_DivisorCycles_UnitFactorizationTheorem
-- name    : Development_EtaleCohomology_DivisorCycles_UnitFactorizationTheorem
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-29T19:04:58.796128+00:00
-- url     : https://prove2.me/theorems/22a3d646-3696-5608-b15a-28fd7406f1e2
-- title:
--   Unit Factorization Theorem
-- statement:
--   Definitions and structural lemmas for Unit Factorization Theorem, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/DivisorCycles/UnitFactorizationTheorem.lean

import Definitions.hex_42.hex_24.Def_Development_EtaleCohomology_DivisorCycles_CycleCount
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
namespace LateralTheory.DivDb.UnitFactorizationTheorem
open LateralTheory.DivDb
variable {C : Type} [Field C] {N n : ℕ}
noncomputable def Dg (p : Fin n → Mat C N) (d : Fin n → C) : Mat C N := ∑ j, d j • p j
def S (A : Subalgebra C (Mat C N)) (p : Fin n → Mat C N) : Set (Mat C N) :=
  {x | ∃ u ∈ Tv A p, ∃ d : Fin n → C, (∀ j, d j ≠ 0) ∧ x = u * Dg p d}
noncomputable def zT (p : Fin n → Mat C N) (T : Finset (Fin n)) : Mat C N := ∑ j ∈ T, p j
def Closed (E : Fin n → Fin n → Mat C N) (T : Finset (Fin n)) : Prop :=
  ∀ i j, E i j ≠ 0 → (i ∈ T ↔ j ∈ T)
section basic
variable {p : Fin n → Mat C N}
variable {A : Subalgebra C (Mat C N)}
end basic
section mu
variable {p : Fin n → Mat C N} {A : Subalgebra C (Mat C N)} {E : Fin n → Fin n → Mat C N}
open Classical in
noncomputable def Bk (E : Fin n → Fin n → Mat C N) (r : Fin n) : Finset (Fin n) :=
  Finset.univ.filter (fun j => E r j ≠ 0)
end mu
section block
variable {p : Fin n → Mat C N} {A : Subalgebra C (Mat C N)} {E : Fin n → Fin n → Mat C N} {r : Fin n}
noncomputable def X (E : Fin n → Fin n → Mat C N) (r : Fin n)
    (M : Matrix {j // j ∈ Bk E r} {j // j ∈ Bk E r} C) : Mat C N := ∑ i, ∑ j, M i j • E i j
noncomputable def Ψ (p : Fin n → Mat C N) (E : Fin n → Fin n → Mat C N) (r : Fin n)
    (M : Matrix {j // j ∈ Bk E r} {j // j ∈ Bk E r} C) : Mat C N := 1 - zT p (Bk E r) + X E r M
end block
section final
variable {p : Fin n → Mat C N} {A : Subalgebra C (Mat C N)} {E : Fin n → Fin n → Mat C N} {r : Fin n}
noncomputable def dd (E : Fin n → Fin n → Mat C N) (r : Fin n) (D : {j // j ∈ Bk E r} → C) :
    Fin n → C := fun j => if h : j ∈ Bk E r then D ⟨j, h⟩ else 1
end final
end LateralTheory.DivDb.UnitFactorizationTheorem


