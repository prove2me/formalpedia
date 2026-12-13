-- Prove2me | Definitions.hex_97.hex_84.Def_DSubmissionAdaptiveNativeCompatibility
-- name    : DSubmissionAdaptiveNativeCompatibility
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-13T16:47:31.469949+00:00
-- url     : https://prove2.me/theorems/97845b82-ba84-5800-b438-cecb6b4c9523
-- title:
--   D module Submission.AdaptiveNativeCompatibility
-- statement:
--   Modules of the exact DFT construction in the RAM model whose worst-case work is little-o of the submitted envelope n*sqrt(log n)*exp(cubeUpper*sqrt(log log n)). mvp593/math exact-dft (Bebel).
-- source:
--   mvp593/math exact-dft/publish (Apache-2.0; Joseph Bebel adaptive construction, AnanasClassic RAM template, Gigabyte0x1337 wrapper). Retargeted v4.34.1->v4.33.1 (ite/dite/prod renames, measurable_pi_iff, finsum_le_finsum', List dedup/get_inj renames, closureCommRingOfComm fun-form, Classical.not_imp, idxOf bif fixes, heartbeat bumps).

import Mathlib
import Definitions.hex_b6.hex_cc.Def_DSubmissionCompilerLayout

/-! Facts used by the adaptive proof that PR 223 does not carry, and
argument-order wrappers for the two existing loop lemmas. Both
compilers use the same pinned RAM syntax and semantics. -/

namespace OAI.PowerSaving.Tape
variable {α : Type*}

theorem look_set_ne (v : Tape α) (i j z y) (h : j ≠ i) :
    (v.set i y).look j z = v.look j z := by
  by_cases j < v.len <;> simp [look, set, *]

theorem look_set_eq (v : Tape α) (i z y) (h : i < v.len) :
    (v.set i y).look i z = y := by simp [look, set, h]

@[simp] theorem sow_zero (n : ℕ) (z : α) (f : ℕ → ℕ × α) :
    sow n 0 z f = tab n (fun _ => z) := rfl

@[simp] theorem sow_succ (n k : ℕ) (z : α) (f : ℕ → ℕ × α) :
    sow n (k+1) z f = (sow n k z f).set (f k).1 (f k).2 := rfl

theorem sow_consecutive (n : ℕ) (z : α) (f : ℕ → α) :
    (sow n n z fun i => (i,f i)) = tab n f := sow_tab n z f

end OAI.PowerSaving.Tape

namespace OAI.PowerSaving.RAM.Bill
open Finset
variable {α : Type*}

theorem word_ok {x p : ℕ} (h : x ≤ p) : (word x).OK x 1 p :=
  ⟨rfl,le_rfl,h,trivial⟩

theorem native_steps_ok {v : ℕ → α} {f : ℕ → α → Bill α}
    (W : ℕ → ℕ) (n p : ℕ) (hn : n ≤ p)
    (h : ∀ i, i < n → (f i (v i)).OK (v (i+1)) (W i) p) :
    (steps (v 0) f n).OK (v n) (1+∑ i ∈ range n, (W i+1)) p := steps_ok (A := W) hn h

theorem native_sow_ok {v : ℕ → ℕ × α} {f : ℕ → Bill (ℕ × α)}
    (W : ℕ → ℕ) (len n p : ℕ) (z : α) (hl : len ≤ p) (hn : n ≤ p)
    (h : ∀ i, i < n → (f i).OK (v i) (W i) p) :
    (sow len n z f).OK (Tape.sow len n z v)
      ((1+∑ i ∈ range n, (W i+2))+(1+len)) p := sow_ok W z hl hn h

end OAI.PowerSaving.RAM.Bill

namespace OAI.PowerSaving.RAM.Bench.Grain
variable {I : Type*} {allow : Bool} {b : Bench allow I} {S x y : I → ℕ}

theorem sub (h : b.Grain S x) (g : b.Grain S y) : b.Grain S fun i => x i-y i :=
  ⟨PolyCan.wsub h.dry g.dry h.small.sub,h.small.sub⟩

end OAI.PowerSaving.RAM.Bench.Grain


