-- Prove2me | solution 1 for Formalism.RepresentationBoundsCohomology.N2.residue_finite_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T18:40:01.802371+00:00
-- url     : https://prove2.me/submissions/705a4e29-1dd8-493e-ae68-866d86871a05

import Definitions.hex_6d.hex_fa.Def_Formalism_WachLatticeTwists_LagrangeExtensionCocycles_Statement
import Definitions.hex_ab.hex_37.Def_Formalism_WachLatticeTwists_LagrangeExtensionCocycles_ExtensionCocycleProofs_ResidueQuotientHolds

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.RepresentationBoundsCohomology Formalism.RepresentationBoundsCohomology.N2
namespace Formalism.RepresentationBoundsCohomology.N2
theorem _root_.solution : StatResFinite := by
  unfold StatResFinite
  intro n _ ℓ c s H hℓ hrec i m
  have hq : (0:ℝ) < ℓ - 1 := by linarith
  induction m with
  | zero => simp
  | succ m ih =>
    have h1 := hrec (i + ((m + 1 : ℕ) : ZMod n))
    have he : i + ((m + 1 : ℕ) : ZMod n) - 1 = i + (m : ZMod n) := by
      push_cast
      ring
    rw [he] at h1
    have hpow : 0 < (ℓ - 1) ^ m := pow_pos hq m
    have h2 : s (i + (m : ZMod n)) / (ℓ - 1) ^ m ≤
        (H (i + ((m + 1 : ℕ) : ZMod n)) + c + 3 + s (i + ((m + 1 : ℕ) : ZMod n)) / (ℓ - 1)) / (ℓ - 1) ^ m := by
      rw [div_eq_mul_inv, div_eq_mul_inv _ ((ℓ - 1) ^ m)]
      exact mul_le_mul_of_nonneg_right h1 (inv_nonneg.mpr hpow.le)
    have h3 : (H (i + ((m + 1 : ℕ) : ZMod n)) + c + 3 + s (i + ((m + 1 : ℕ) : ZMod n)) / (ℓ - 1)) / (ℓ - 1) ^ m =
        (H (i + ((m + 1 : ℕ) : ZMod n)) + c + 3) / (ℓ - 1) ^ m + s (i + ((m + 1 : ℕ) : ZMod n)) / (ℓ - 1) ^ (m + 1) := by
      rw [pow_succ, ← div_div]
      ring
    rw [Finset.sum_range_succ]
    linarith
end Formalism.RepresentationBoundsCohomology.N2
