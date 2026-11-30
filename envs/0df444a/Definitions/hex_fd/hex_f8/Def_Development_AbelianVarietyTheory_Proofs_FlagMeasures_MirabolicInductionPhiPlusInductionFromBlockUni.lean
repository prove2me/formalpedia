-- Prove2me | Definitions.hex_fd.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MirabolicInductionPhiPlusInductionFromBlockUni
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_MirabolicInductionPhiPlusInductionFromBlockUni
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T04:52:25.475092+00:00
-- url     : https://prove2.me/theorems/fdf8853f-f82d-4b25-8df7-0bef88b82d24
-- title:
--   Mirabolic Induction Phi Plus Induction From Block Uni
-- statement:
--   Definitions and structural lemmas for Mirabolic Induction Phi Plus Induction From Block Uni, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/MirabolicInductionPhiPlusInductionFromBlockUni.lean

import Mathlib
import Definitions.hex_74.hex_31.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsMirClass
import Theorems.hex_a5.hex_0a.Thm_GlobalTheory_GLm_inMir_one

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.GLm.Stages
open Polynomial Formalism.MainNotions.ArithmeticCylinders GlobalTheory.GLq GlobalTheory.GLm
open scoped Classical
variable {g : ℕ} [Fact g.Prime]
theorem mir_mul_apply {n : ℕ} {A : Mt g n} (hA : InMir A) (B : Mt g n) (i j : Fin n) (hi : (i : ℕ) + 1 = n) :
    (A * B) i j = B i j := by
  rw [Matrix.mul_apply, Finset.sum_congr rfl fun k _ => by rw [hA i k hi], ← Matrix.mul_apply, one_mul]
def mir (g n : ℕ) [Fact g.Prime] : Subgroup (Gn g n) where
  carrier := {p | InMir (p : Mt g n)}
  one_mem' := inMir_one n
  mul_mem' := fun {a b} ha hb i j hi => by
    rw [Units.val_mul, mir_mul_apply ha _ i j hi]; exact hb i j hi
  inv_mem' := fun {a} ha i j hi => by
    rw [← mir_mul_apply ha ((a⁻¹ : Gn g n) : Mt g n) i j hi, Units.mul_inv]
def ext1 {m : ℕ} (M : Mt g m) : Mt g (m + 1) := fun i j =>
  Fin.lastCases (Fin.lastCases 1 (fun _ => 0) j) (fun i' => Fin.lastCases 0 (fun j' => M i' j') j) i
end GlobalTheory.GLm.Stages
namespace GlobalTheory.GLm
open Polynomial Formalism.MainNotions.ArithmeticCylinders GlobalTheory.GLq GlobalTheory.GLm.Stages
open scoped Classical
end GlobalTheory.GLm


