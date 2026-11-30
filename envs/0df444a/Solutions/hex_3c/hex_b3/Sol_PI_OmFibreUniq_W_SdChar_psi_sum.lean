-- Prove2me | solution 1 for PI.OmFibreUniq.W.SdChar.psi_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T03:32:36.408701+00:00
-- url     : https://prove2.me/submissions/00fed214-be6f-4bc2-a2e9-8715166697bb

import Mathlib
import Definitions.hex_36.hex_da.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerOrbitVolume_ExistsUnifFv
import Definitions.hex_85.hex_fc.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerOrbitVolume_DetAdmA
import Definitions.hex_90.hex_6b.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HaarFibreUniqueness_SdExChar
import Theorems.hex_3b.hex_82.Thm_PI_OmFibreUniq_W_SdChar_psi_zero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.OmFibreUniq PI.OmFibreUniq.W PI.OmFibreUniq.W.SdChar
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes MeasureTheory Topology Filter NumberField IsDedekindDomain
variable {F : Type} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F))
  (ψ0 : Fv F v → ℂ) (hψc : Continuous ψ0) (hψa : ∀ r s, ψ0 (r + s) = ψ0 r * ψ0 s)
  (hψn : ∀ r, ‖ψ0 r‖ = 1)
include hψa hψn
namespace PI.OmFibreUniq.W.SdChar
theorem _root_.solution {ι : Type} (s : Finset ι) (f : ι → Fv F v) :
    ψ0 (∑ i ∈ s, f i) = ∏ i ∈ s, ψ0 (f i) := by
  classical
  induction s using Finset.induction_on
  · simp [psi_zero v ψ0 hψa hψn]
  · rename_i a s ha ih
    rw [Finset.sum_insert ha, hψa, ih, Finset.prod_insert ha]
end PI.OmFibreUniq.W.SdChar
