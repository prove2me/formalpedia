-- Prove2me | solution 1 for Formalism.MainNotions.Proposition5Numerics.bigM_inLow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-10T14:48:39.969292+00:00
-- url     : https://prove2.me/submissions/c4ff75c2-6616-4c0d-8383-f1f4f7456797

import Definitions.hex_18.hex_89.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_PickDefs
import Definitions.hex_ec.hex_d2.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_NoMonMultideg
import Theorems.hex_f9.hex_01.Thm_Formalism_MainNotions_Proposition5Numerics_bigM_pl
import Theorems.hex_89.hex_7f.Thm_Formalism_MainNotions_Proposition5Numerics_bigM_no

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.Proposition5Numerics
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.SourceCleaning Formalism.MainNotions.Pf14 Formalism.MainNotions.PlaneGramData Formalism.MainNotions.TestSideCounting Formalism.MainNotions.TestSideWords
variable {n' r K m : ℕ} [NeZero n'] (Fr : Frames n' r) (p : ℕ) (hk : m + 1 = r + K) {J : ℕ} [NeZero J]
  (nL : ZMod J → ℕ)
variable {Fr p hk nL}
namespace Formalism.MainNotions.Proposition5Numerics
theorem _root_.solution (hinj : Function.Injective fun x : TL J nL r => posOf n' (posTL Fr x))
    (rho : TL J nL r × Fin (r + K) → ℕ) (hrho : ∀ x c, rho (x, c) < lowP Fr p x)
    (bp : TL J nL r × Fin r →₀ ℕ) (bn : TL J nL r × Fin K →₀ ℕ) :
    InLow Fr p hk nL rho (bigM Fr p hk nL rho bp bn) := by
  refine ⟨fun x a => ?_, fun x b => ?_⟩
  · rw [bigM_pl hinj, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hrho _ _)]
  · rw [bigM_no hinj, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hrho _ _)]
end Formalism.MainNotions.Proposition5Numerics
