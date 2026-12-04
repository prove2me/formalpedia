-- Prove2me | solution 1 for GlobalTheory.HWL.Rational.sat_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T06:42:19.126934+00:00
-- url     : https://prove2.me/submissions/ee30be5f-0012-44d2-bed2-b4b22b74bdc0

import Mathlib
import Definitions.hex_b8.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataNLoc
import Definitions.hex_f6.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MatrixFrobeniusSubOneBijectiveModSubring
import Definitions.hex_6f.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PadicClosed
import Theorems.hex_2d.hex_74.Thm_GlobalTheory_Decompl_Near_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations GlobalTheory.Decompl
open GlobalTheory GlobalTheory.HWL GlobalTheory.HWL.Rational
variable {R E B : Type} [CommRing R] [CommRing E] [CommRing B] {p : ℕ}
namespace GlobalTheory.HWL.Rational
theorem _root_.solution (j : E →+* R) (htf : ∀ x : R, (p : R) * x = 0 → x = 0)
    (hs : ∀ (x : E) (y : R), j x = (p : R) * y → ∃ x', x = (p : E) * x')
    (k : ℕ) : ∀ (x : E) (y : R), j x = (p : R) ^ k * y → ∃ x', x = (p : E) ^ k * x' := by
  induction k with
  | zero => intro x _ _; exact ⟨x, by ring⟩
  | succ k ih =>
    intro x y h
    obtain ⟨x', rfl⟩ := hs x ((p : R) ^ k * y) (by rw [h]; ring)
    rw [map_mul, map_natCast] at h
    obtain ⟨x'', rfl⟩ := ih x' y (sub_eq_zero.mp (htf _ (by linear_combination h)))
    exact ⟨x'', by ring⟩
end GlobalTheory.HWL.Rational
