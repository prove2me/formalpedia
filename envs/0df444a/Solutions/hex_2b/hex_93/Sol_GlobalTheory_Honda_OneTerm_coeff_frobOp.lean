-- Prove2me | solution 1 for GlobalTheory.Honda.OneTerm.coeff_frobOp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T09:02:57.95107+00:00
-- url     : https://prove2.me/submissions/d4b1d722-5389-4687-94fd-7dfb483618f9

import Mathlib
import Definitions.hex_71.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_EndOmega
import Definitions.hex_47.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_NormSubLeMaxOfUltrametricField
import Definitions.hex_0c.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HondaTypeReductionToOneTerm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PowerSeries GlobalTheory.Honda
open GlobalTheory GlobalTheory.Honda GlobalTheory.Honda.OneTerm
variable {K : Type} [NormedField K]
namespace GlobalTheory.Honda.OneTerm
theorem _root_.solution (τ : K →+* K) {q : ℕ} (hq : q ≠ 0) (i : ℕ) (f : K⟦X⟧) (n : ℕ) :
    coeff n (frobOp τ q i f) = if q ^ i ∣ n then (τ ^ i) (coeff (n / q ^ i) f) else 0 := by
  unfold frobOp
  rw [coeff_subst_X_pow (pow_ne_zero _ hq)]
  simp [coeff_map]
end GlobalTheory.Honda.OneTerm
