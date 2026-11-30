-- Prove2me | solution 1 for GlobalTheory.SymSqForm.Good.diag_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T12:16:13.151102+00:00
-- url     : https://prove2.me/submissions/03045cb1-7471-4321-ab9c-abe25a714579

import Mathlib
import Definitions.hex_ca.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryInvariantHermitianFormSymmEqSmulTrace
import Theorems.hex_da.hex_07.Thm_GlobalTheory_SymSqForm_Good_inv_Q
import Theorems.hex_3f.hex_bb.Thm_GlobalTheory_SymSqForm_refl_mem
import Theorems.hex_c4.hex_f7.Thm_GlobalTheory_SymSqForm_refl_apply

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open GlobalTheory
open GlobalTheory.SymSqForm
variable {n : ℕ}
variable {f : Matrix (Fin n) (Fin n) ℂ → Matrix (Fin n) (Fin n) ℂ → ℂ}
namespace GlobalTheory.SymSqForm
namespace Good
theorem _root_.solution (hf : Good f) (a b : Fin n) :
    f (Q (e a) (e a)) (Q (e a) (e a)) = f (Q (e b) (e b)) (Q (e b) (e b)) := by
  by_cases hab : a = b
  · rw [hab]
  set u : Fin n → ℂ := e a - e b with hu_def
  have hu : star u = u := by
    ext x; simp only [u, e, Pi.star_apply, Pi.sub_apply, Pi.single_apply]; split_ifs <;> simp
  have huu : u ⬝ᵥ u = 2 := by
    simp [u, e, hab, Ne.symm hab]; norm_num
  have hk := refl_mem u 1 hu (by simp) (by rw [huu]; ring)
  have hka : (1 - (1:ℂ) • vecMulVec u u) *ᵥ e a = e b := by
    rw [refl_apply]
    have : u ⬝ᵥ e a = 1 := by simp [u, e, hab, Ne.symm hab]
    rw [this, hu_def]; simp
  have := hf.inv_Q ⟨_, hk⟩ (e a) (e a) (e a) (e a)
  simp only [hka] at this
  exact this.symm
end Good
end GlobalTheory.SymSqForm
