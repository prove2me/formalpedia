-- Prove2me | Definitions.hex_c9.hex_57.Def_NRR_Representation_ZeroSum
-- name    : NRR_Representation_ZeroSum
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-27T21:52:05.192846+00:00
-- url     : https://prove2.me/theorems/c957eca0-f0cb-5719-b6ea-7c92315d2e7a
-- title:
--   Zero Sum
-- statement:
--   Definitions and structural lemmas for Zero Sum, from Arseniy Akopyan (akopjan/NRR-AAK; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Planar convex fair partitions with equal area and equal perimeter development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Representation/ZeroSum.lean

import Mathlib
set_option autoImplicit true
namespace NRR
variable {n : ℕ}
def ZeroSum (n : ℕ) : Type :=
  {v : Fin n → ℝ // ∑ i, v i = 0}
instance : TopologicalSpace (ZeroSum n) :=
  instTopologicalSpaceSubtype
instance : T2Space (ZeroSum n) :=
  inferInstanceAs (T2Space {v : Fin n → ℝ // ∑ i, v i = 0})
instance : CoeFun (ZeroSum n) (fun _ => Fin n → ℝ) where
  coe v := v.val
@[simp] theorem ZeroSum.sum_coe (v : ZeroSum n) :
    ∑ i, v i = 0 :=
  v.property
theorem ZeroSum.ext {v w : ZeroSum n} (h : ∀ i, v i = w i) : v = w :=
  Subtype.ext (funext h)
instance : Zero (ZeroSum n) :=
  ⟨⟨0, by simp⟩⟩
@[simp] theorem ZeroSum.zero_apply (i : Fin n) :
    (0 : ZeroSum n) i = 0 :=
  rfl
def ZeroSum.mk' (v : Fin n → ℝ) (hv : ∑ i, v i = 0) : ZeroSum n :=
  ⟨v, hv⟩
def ZeroSum.relabel (σ : Equiv.Perm (Fin n)) (v : ZeroSum n) : ZeroSum n :=
  { val := fun i => v (σ.symm i)
    property := by
      simpa using σ.symm.sum_comp (fun i => v i) }
@[simp] theorem ZeroSum.relabel_apply (σ : Equiv.Perm (Fin n)) (v : ZeroSum n) (i : Fin n) :
    ZeroSum.relabel σ v i = v (σ.symm i) := rfl
@[simp] theorem ZeroSum.relabel_one (v : ZeroSum n) :
    ZeroSum.relabel 1 v = v := by
  apply ZeroSum.ext
  intro i
  rfl
theorem ZeroSum.relabel_mul (σ τ : Equiv.Perm (Fin n)) (v : ZeroSum n) :
    ZeroSum.relabel (σ * τ) v =
      ZeroSum.relabel σ (ZeroSum.relabel τ v) := by
  apply ZeroSum.ext
  intro i
  simp [ZeroSum.relabel_apply]
  rfl
instance : MulAction (Equiv.Perm (Fin n)) (ZeroSum n) where
  smul σ v := ZeroSum.relabel σ v
  one_smul v := ZeroSum.relabel_one v
  mul_smul σ τ v := ZeroSum.relabel_mul σ τ v
end NRR


