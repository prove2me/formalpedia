-- Prove2me | Definitions.hex_3d.hex_26.Def_HRC_CORE1
-- name    : HRC_CORE1
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-29T16:49:26.295133+00:00
-- url     : https://prove2.me/theorems/3d261be3-2ed3-5b89-aaf4-372c9b31f90c
-- title:
--   Hypergraph recovery library, part CORE1 (CORE)
-- statement:
--   Part `HRC_CORE1` of the Lean library behind the formalization of the main theorem (Theorem 1.1) of *Hypergraph Recovery from Anonymous Projection Streams* (Zhang, Chen, Shen; STOC 2027). The library implements the paper's linear sketches and decoders as explicit, computable algorithms on lists, bits and naturals, and proves their correctness, resource bounds and success probabilities. This file contains only definitions and fully proved lemmas (no axioms, no `sorry`).
--
--   Modules contained in this part, in dependency order (each in its own `section`):
--
--   - `Solutions.CORE.Regs`: CORE / Regs — the register convention (shared by all components) and its linearity
--
--   It builds on the parts `HRC_ALG1`, `HRC_PR1`.
-- source:
--   Zhang–Chen–Shen, Hypergraph Recovery from Anonymous Projection Streams, STOC 2027 #167, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/167.pdf;

import Mathlib
import Definitions.hex_4e.hex_e4.Def_HRC_ALG1
import Definitions.hex_3f.hex_6a.Def_HRC_PR1

section
namespace HypRecov.CORE
open HypRecov.ALG Finset
variable {n : ℕ}
noncomputable def regV (q m : ℕ) (g : List ℕ → ℕ) (y : Finset (Fin n) → ℤ) : ℕ :=
  ((∑ B : Finset (Fin n), y B * (if B.card = q then (g (canon B) : ℤ) else 0) : ℤ) : ZMod m).val
noncomputable def valsOf (q : ℕ) (md : List ℕ) (g : ℕ → List ℕ → ℕ) (y : Finset (Fin n) → ℤ) :
    List ℕ :=
  (List.range md.length).map fun i => regV q (md.getD i 1) (g i) y
def catG (a : ℕ) (g₁ g₂ : ℕ → List ℕ → ℕ) (i : ℕ) (A : List ℕ) : ℕ :=
  if i < a then g₁ i A else g₂ (i - a) A
theorem length_valsOf (q : ℕ) (md : List ℕ) (g : ℕ → List ℕ → ℕ) (y : Finset (Fin n) → ℤ) :
    (valsOf q md g y).length = md.length := by simp [valsOf]
theorem getD_valsOf (q : ℕ) (md : List ℕ) (g : ℕ → List ℕ → ℕ) (y : Finset (Fin n) → ℤ) {i : ℕ}
    (hi : i < md.length) : (valsOf q md g y).getD i 0 = regV q (md.getD i 1) (g i) y := by
  simp [valsOf, List.getD_eq_getElem?_getD, hi]
theorem valsOf_append (q : ℕ) (md₁ md₂ : List ℕ) (g₁ g₂ : ℕ → List ℕ → ℕ)
    (y : Finset (Fin n) → ℤ) :
    valsOf q (md₁ ++ md₂) (catG md₁.length g₁ g₂) y = valsOf q md₁ g₁ y ++ valsOf q md₂ g₂ y := by
  unfold valsOf
  rw [List.length_append, List.range_add, List.map_append, List.map_map]
  congr 1
  · apply List.map_congr_left
    intro i hi
    have hi' : i < md₁.length := List.mem_range.1 hi
    unfold catG
    simp [hi', List.getD_eq_getElem?_getD, List.getElem?_append_left hi']
  · apply List.map_congr_left
    intro i _
    unfold catG
    simp [List.getD_eq_getElem?_getD, List.getElem?_append_right]
theorem valsOf_congr (q : ℕ) (md : List ℕ) (g g' : ℕ → List ℕ → ℕ) (y : Finset (Fin n) → ℤ)
    (h : ∀ i, i < md.length → g i = g' i) : valsOf q md g y = valsOf q md g' y := by
  unfold valsOf
  apply List.map_congr_left
  intro i hi
  rw [h i (List.mem_range.1 hi)]
theorem cast_regV (q m : ℕ) [NeZero m] (g : List ℕ → ℕ) (y : Finset (Fin n) → ℤ) :
    ((regV q m g y : ℕ) : ZMod m) =
      ((∑ B : Finset (Fin n), y B * (if B.card = q then (g (canon B) : ℤ) else 0) : ℤ) : ZMod m) := by
  unfold regV; rw [ZMod.natCast_zmod_val]
theorem regV_zero (q m : ℕ) (g : List ℕ → ℕ) : regV q m g (0 : Finset (Fin n) → ℤ) = 0 := by
  simp [regV]
theorem regV_add (q m : ℕ) (hm : 0 < m) (g : List ℕ → ℕ) (y y' : Finset (Fin n) → ℤ) :
    regV q m g (y + y') = (regV q m g y + regV q m g y') % m := by
  have : NeZero m := ⟨hm.ne'⟩
  unfold regV
  rw [← ZMod.val_add]
  congr 1
  push_cast
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun B _ => ?_
  simp only [Pi.add_apply]; push_cast; ring
theorem regV_sub (q m : ℕ) (hm : 0 < m) (g : List ℕ → ℕ) (y y' : Finset (Fin n) → ℤ) :
    regV q m g (y - y') = (regV q m g y + (m - regV q m g y')) % m := by
  have : NeZero m := ⟨hm.ne'⟩
  have hlt : ∀ y'' : Finset (Fin n) → ℤ, regV q m g y'' < m := fun _ => ZMod.val_lt _
  have hle := (hlt y').le
  have e : ((regV q m g (y - y') : ℕ) : ZMod m) =
      (((regV q m g y + (m - regV q m g y')) % m : ℕ) : ZMod m) := by
    rw [ZMod.natCast_mod, Nat.cast_add, Nat.cast_sub hle, ZMod.natCast_self, zero_sub,
      ← sub_eq_add_neg, cast_regV, cast_regV, cast_regV, ← Int.cast_sub]
    congr 1
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun B _ => ?_
    simp only [Pi.sub_apply]; ring
  rw [ZMod.natCast_eq_natCast_iff'] at e
  rwa [Nat.mod_eq_of_lt (hlt _), Nat.mod_eq_of_lt (Nat.mod_lt _ hm)] at e
theorem regV_single (q m : ℕ) (hm : 0 < m) (g : List ℕ → ℕ) (y : Finset (Fin n) → ℤ)
    (B : Finset (Fin n)) (hB : B.card = q) (Δ : ℤ) :
    regV q m g (y + Pi.single B Δ) =
      (((regV q m g y : ℤ) + Δ * (g (canon B) : ℤ)) % (m : ℤ)).toNat := by
  have : NeZero m := ⟨hm.ne'⟩
  have key : ((∑ A : Finset (Fin n), (y + Pi.single B Δ : Finset (Fin n) → ℤ) A *
      (if A.card = q then (g (canon A) : ℤ) else 0) : ℤ) : ZMod m) =
      (((regV q m g y : ℤ) + Δ * (g (canon B) : ℤ) : ℤ) : ZMod m) := by
    rw [Int.cast_add, Int.cast_natCast, cast_regV, ← Int.cast_add]
    congr 1
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
    congr 1
    rw [Finset.sum_eq_single B (fun A _ hA => by simp [Pi.single_apply, hA]) (by simp)]
    simp [hB]
  have h1 : regV q m g (y + Pi.single B Δ) =
      ((((regV q m g y : ℤ) + Δ * (g (canon B) : ℤ) : ℤ) : ZMod m)).val := congrArg ZMod.val key
  rw [h1]
  have h := ZMod.val_intCast (n := m) ((regV q m g y : ℤ) + Δ * (g (canon B) : ℤ))
  omega
end HypRecov.CORE

end


