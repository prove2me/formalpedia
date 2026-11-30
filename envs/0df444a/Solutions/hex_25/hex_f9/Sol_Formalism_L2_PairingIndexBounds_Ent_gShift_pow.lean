-- Prove2me | solution 1 for Formalism.L2.PairingIndexBounds.Ent.gShift_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T18:26:25.819259+00:00
-- url     : https://prove2.me/submissions/3550f4e9-375d-4b86-b79e-c72734af1214

import Definitions.hex_24.hex_2e.Def_Formalism_LocalToGlobal_PairingIndexBounds_RowActionCoefficients_WeylComplementInDetCoeffSpan
import Definitions.hex_3a.hex_e8.Def_Formalism_LocalToGlobal_PairingIndexBounds_RowActionCoefficients_AdmissibleInterpolation_WeylComplementDetCoeffSpan
import Theorems.hex_9b.hex_38.Thm_Formalism_L2_PairingIndexBounds_Ent_gShift_mul
import Theorems.hex_d4.hex_ca.Thm_Formalism_L2_PairingIndexBounds_Ent_gShift_one

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
noncomputable section
open Formalism Formalism.L2 Formalism.L2.PairingIndexBounds Formalism.L2.PairingIndexBounds.Ent
open Formalism.GradedWeylDivisibility Formalism.L2.G.Model.TS Formalism.L2.G.Pend
variable {r : ℕ} (ht : Fin r → ℤ)
variable {ht}
namespace Formalism.L2.PairingIndexBounds.Ent
theorem _root_.solution {R : Type*} [CommRing R] {n : ℕ}
    {P : Polynomial (MvPolynomial (Fin r × Fin n) R)} {μ δ : ℤ}
    (hP : GShift ht P μ δ) (e : ℕ) : GShift ht (P ^ e) (e • μ) δ := by
  induction e with
  | zero => rw [pow_zero, zero_smul]; exact gShift_one δ
  | succ e ih => rw [pow_succ, succ_nsmul]; exact gShift_mul ih hP
end Formalism.L2.PairingIndexBounds.Ent
