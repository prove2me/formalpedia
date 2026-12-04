-- Prove2me | solution 1 for GlobalTheory.HCXi.LeOne.lintegral_vHalf_sq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T19:06:23.573382+00:00
-- url     : https://prove2.me/submissions/fa73fb34-e2c5-4237-997a-957882c838ca

import Mathlib
import Definitions.hex_16.hex_77.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_IsKMeas
import Definitions.hex_38.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_FrameIsotropicOrthonormal
import Definitions.hex_fe.hex_33.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_GramPositiveVolumeContinuous
import Definitions.hex_e1.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_MaximalCompactSubgroupProperties
import Definitions.hex_21.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_BlockEmbConjTranspose
import Definitions.hex_2c.hex_22.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_ExistsCompactHaarMeasure
import Definitions.hex_83.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_KsetTransitiveOfGram
import Definitions.hex_f0.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_HalfVolumeLeviRecursionStatement
import Definitions.hex_fa.hex_34.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_SphericalFunctionLeOne
import Theorems.hex_b7.hex_eb.Thm_GlobalTheory_HCXi_LeOne_base
import Theorems.hex_db.hex_0b.Thm_GlobalTheory_HCXi_LeOne_step

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.B2 GlobalTheory.HCXi
open scoped ENNReal ComplexOrder
open GlobalTheory GlobalTheory.HCXi GlobalTheory.HCXi.LeOne
namespace GlobalTheory.HCXi.LeOne
theorem _root_.solution : ∀ (k r : ℕ) (μK : Measure (Mt k r)), 1 ≤ k → IsKMeas k r μK → ∀ g ∈ GV k r,
    (∫⁻ κ : Mt k r, ENNReal.ofReal (vHalf k r (g * Matrix.of κ)) ^ 2 ∂μK) = 1 := by
  intro k r μK hk
  induction r with
  | zero => exact base k μK hk
  | succ r ih =>
    have key : ∀ s : ℕ, s = 1 + r → ∀ μ : Measure (Mt k s), IsKMeas k s μ → ∀ g ∈ GV k s,
        (∫⁻ κ : Mt k s, ENNReal.ofReal (vHalf k s (g * Matrix.of κ)) ^ 2 ∂μ) = 1 := by
      rintro s rfl
      exact step k r hk ih
    exact key _ (Nat.add_comm _ _) μK
end GlobalTheory.HCXi.LeOne
