-- Prove2me | solution 1 for P2M_GlobalTheory_RootAdjoin_eval__residue_zero_e471f22e4e0f
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T02:24:03.1827+00:00
-- url     : https://prove2.me/submissions/8035a855-ca2a-44f2-bc24-3e3e172e6a72

import Mathlib
import Definitions.hex_56.hex_06.Def_ReciprocityTheory_CommutativeAlgebra_SaturatedChains_Integral
import Definitions.hex_fd.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsRegularAdjoinRoots

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing
open MvPolynomial
open GlobalTheory GlobalTheory.RootAdjoin
variable {R : Type} [CommRing R] {r : ℕ} (n : ℕ) (x : Fin r → R)
namespace GlobalTheory.RootAdjoin
theorem _root_.solution {R : Type} [CommRing R] [IsLocalRing R] {r : ℕ}
    (f : MvPolynomial (Fin r) R) : eval₂ (residue R) 0 f = residue R (constantCoeff f) := by
  induction f using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp
end GlobalTheory.RootAdjoin
