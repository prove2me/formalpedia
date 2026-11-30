-- Prove2me | solution 1 for Formalism.MainNotions.N.Ln34.gradNPf_unit_nat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T11:27:31.078383+00:00
-- url     : https://prove2.me/submissions/f80fac9d-c2d4-4bef-9481-df7c8c558e55

import Mathlib
import Definitions.hex_8d.hex_b1.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_GradNPfC
import Theorems.hex_c7.hex_2e.Thm_Formalism_MainNotions_N_Ln34_gradNPf_unit_one_add

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Ln34
open Finset
variable {L O : Type*} [Field L] [CommRing O] (v : AddValuation L (WithTop ℚ)) (ι : O →+* L)
  (hι : Function.Injective ι) (hR : ∀ x : L, 0 ≤ v x ↔ ∃ a : O, ι a = x)
include hι hR
namespace Formalism.MainNotions.N.Ln34
theorem _root_.solution (l : ℕ) (hp : l.Prime) (hl : v (l : L) = 1) (m : ℕ) (hm : ¬ l ∣ m) :
    IsUnit (m : O) := by
  have hcop : Nat.Coprime l m := (Nat.Prime.coprime_iff_not_dvd hp).2 hm
  have hb : ((Nat.gcd l m : ℕ) : ℤ) = (l : ℤ) * Nat.gcdA l m + (m : ℤ) * Nat.gcdB l m :=
    Nat.gcd_eq_gcd_ab l m
  rw [show Nat.gcd l m = 1 from hcop] at hb
  have hO : (m : O) * ((Nat.gcdB l m : ℤ) : O) = 1 + (l : O) * (-((Nat.gcdA l m : ℤ) : O)) := by
    have h := congrArg (fun z : ℤ => (z : O)) hb
    push_cast at h
    linear_combination -1 * h
  have hlO : v (ι (l : O)) = 1 := by rw [_root_.map_natCast]; exact hl
  have hu := gradNPf_unit_one_add v ι hι hR (l : O) (-((Nat.gcdA l m : ℤ) : O)) hlO
  rw [← hO] at hu
  exact isUnit_of_mul_isUnit_left hu
end Formalism.MainNotions.N.Ln34
