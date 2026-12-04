-- Prove2me | solution 1 for GlobalTheory.HWL.MatDecompl.pole_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T07:12:56.719598+00:00
-- url     : https://prove2.me/submissions/786f95fa-b4f6-4d07-9007-629860be7d78

import Mathlib
import Definitions.hex_d9.hex_19.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ConvZero
import Definitions.hex_60.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemRangeOfFrobeniusEquationCyclotomicFixed
import Definitions.hex_ee.hex_62.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SeriesOfPrecomplete
import Theorems.hex_8c.hex_e0.Thm_GlobalTheory_HWL_MatDecompl_NearM_add
import Theorems.hex_08.hex_15.Thm_GlobalTheory_HWL_MatDecompl_Conj_trans
import Theorems.hex_00.hex_16.Thm_GlobalTheory_Decompl_Near_add
import Theorems.hex_43.hex_e0.Thm_GlobalTheory_Decompl_Near_of_mul
import Theorems.hex_cc.hex_a4.Thm_GlobalTheory_Decompl_Near_pow_mul
import Theorems.hex_2d.hex_74.Thm_GlobalTheory_Decompl_Near_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct GlobalTheory.HWL GlobalTheory.Decompl GlobalTheory.FrobDescent
noncomputable section
open GlobalTheory GlobalTheory.HWL GlobalTheory.HWL.MatDecompl
variable {E A R : Type} [CommRing E] [CommRing A] [CommRing R] {n : Type} [Fintype n]
  [DecidableEq n] {ι : A →+* R} {p : ℕ} {t : R}
namespace GlobalTheory.HWL.MatDecompl
theorem _root_.solution {φ : R →+* R} (h3 : ∀ m x, Near ι p t m x → Near ι p t (p * m) (φ x))
    (hφt : (p : R) ∣ t ^ p - φ t) (N K : ℕ) (x : R) (h : Near ι p t 0 (t ^ K * x)) :
    Near ι p t 0 (t ^ (p ^ N * K) * (φ ^ N) x) := by
  induction N with
  | zero => rw [pow_zero, one_mul]; exact h
  | succ N ih =>
    have h1 := h3 _ _ ih
    obtain ⟨r, hr⟩ := hφt.trans (sub_dvd_pow_sub_pow _ _ (p ^ N * K))
    have h2 := h1.add (Near.of_mul (p * 0) (r * φ ((φ ^ N) x)))
    rw [map_mul, map_pow, ← mul_assoc, ← hr, ← add_mul, add_sub_cancel, ← pow_mul,
      ← mul_assoc] at h2
    rw [pow_succ', pow_succ']
    exact h2
end GlobalTheory.HWL.MatDecompl
