-- Prove2me | solution 1 for GlobalTheory.MomOne.OKArith.coord_unique
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T12:54:33.431732+00:00
-- url     : https://prove2.me/submissions/99f4138d-1981-4f33-b847-b88bd016ab41

import Mathlib
import Definitions.hex_99.hex_f2.Def_Development_AbelianVarietyTheory_Definitions_Jets_CmLatticeCommutatorPairingPowEqOneOfGoodLift
import Definitions.hex_22.hex_91.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ImagQuadraticMaximalOrderArithmeticAtSplitPrime
import Theorems.hex_25.hex_76.Thm_GlobalTheory_MomOne_OKArith_im_w

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PowerSeries GlobalTheory.MomOne
open scoped ComplexConjugate BigOperators Topology
open GlobalTheory GlobalTheory.MomOne GlobalTheory.MomOne.OKArith
namespace GlobalTheory.MomOne.OKArith
theorem _root_.solution {d : ℕ} (hd : 0 < d) {u v u' v' : ℤ}
    (h : (u : ℂ) + (v : ℂ) * wK d = u' + v' * wK d) : u = u' ∧ v = v' := by
  have hs : 0 < Real.sqrt d := Real.sqrt_pos.2 (by exact_mod_cast hd)
  have h1 := congrArg Complex.im h
  simp [im_w, hs.ne'] at h1
  have hv : v = v' := h1
  subst hv
  have : (u : ℂ) = u' := by linear_combination h
  exact ⟨by exact_mod_cast this, rfl⟩
end GlobalTheory.MomOne.OKArith
