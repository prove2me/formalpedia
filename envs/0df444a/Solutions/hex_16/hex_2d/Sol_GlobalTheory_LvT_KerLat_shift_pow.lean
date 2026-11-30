-- Prove2me | solution 1 for GlobalTheory.LvT.KerLat.shift_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T02:39:25.341632+00:00
-- url     : https://prove2.me/submissions/18dff5b7-053f-4e4c-b53d-ccb1af3f35d4

import Mathlib
import Definitions.hex_9e.hex_25.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_FormsStable
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_4b.hex_e3.Def_Formalism_GradedWeylDivisibility_FockSpaceTableaux_LClosedeqLemmas
import Definitions.hex_6d.hex_13.Def_Formalism_GradedWeylDivisibility_FockSpaceTableaux_NablaLTwist
import Definitions.hex_a6.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_LevelPrimePowSmulMemValueLatticeErase
import Theorems.hex_0f.hex_38.Thm_GlobalTheory_LvT_KerLat_shift_mul
import Theorems.hex_23.hex_14.Thm_GlobalTheory_LvT_KerLat_shift_one

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LvT GlobalTheory.LvT.KerLat
open MvPolynomial Formalism.GradedWeylDivisibility
namespace GlobalTheory.LvT.KerLat
theorem _root_.solution {R : Type} [CommRing R] {r n : ℕ}
    {P : Polynomial (MvPolynomial (Fin r × Fin n) R)} {μ δ : Fin r → ℤ}
    (hP : Shift P μ δ) (e : ℕ) : Shift (P ^ e) (e • μ) δ := by
  induction e with
  | zero => rw [pow_zero, zero_smul]; exact shift_one δ
  | succ e ih => rw [pow_succ, succ_nsmul]; exact shift_mul ih hP
end GlobalTheory.LvT.KerLat
