-- Prove2me | solution 1 for PI.SelfDualBridge.W.sd_trP
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T10:32:28.713023+00:00
-- url     : https://prove2.me/submissions/bd35c886-3161-46f5-87e6-6d6194722011

import Mathlib
import Definitions.hex_b2.hex_03.Def_Formalism_PeriodIntegrals_SelfDualBridge
import Definitions.hex_17.hex_59.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HaarFibreUniqueness_Development
import Definitions.hex_1e.hex_f7.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HaarFibreUniqueness_SdExAbs
import Definitions.hex_2e.hex_ed.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HaarFibreUniqueness_AdditiveCharacterNontrivial
import Definitions.hex_bb.hex_4c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerOrbitVolume_SdDual
import Definitions.hex_d5.hex_b4.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerOrbitVolume_TensTop
import Definitions.hex_1f.hex_2c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdelicLocalCompactness_T2SpaceTensorProductFiniteExtension
import Definitions.hex_5e.hex_99.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SelfDualContinuity_ContinuousReTupSymm
import Theorems.hex_fc.hex_ae.Thm_PI_SelfDualBridge_W_localTracePairing_add_left
import Theorems.hex_05.hex_ae.Thm_PI_SelfDualBridge_W_localTracePairing_smul_left
import Theorems.hex_1f.hex_8d.Thm_PI_SelfDualBridge_W_localTracePairing_comm
import Theorems.hex_7a.hex_1c.Thm_PI_SelfDualBridge_W_continuous_localTracePairing
import Theorems.hex_ae.hex_1c.Thm_PI_SelfDualBridge_W_dualAt_trP
import Theorems.hex_68.hex_f8.Thm_PI_OmFibreUniq_W_SdAbs_exists_selfDual_measure


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.SelfDualBridge PI.SelfDualBridge.W
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes MeasureTheory NumberField IsDedekindDomain
open PI.OmFibreUniq PI.OmFibreUniq.W PI.OmFibreUniq.W.Sd PI.OmFibreUniq.W.SdAbs
open PI.VolStabSW PI.VolStabSW.SdUniqW PI.VolStabSW.SdDualW PI.AdicCompletionValuation
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  (v : HeightOneSpectrum (𝓞 F))
namespace PI.SelfDualBridge.W
theorem _root_.solution (ψ0 : Fv F v → ℂ) (hψc : Continuous ψ0) (hψa : ∀ r s, ψ0 (r + s) = ψ0 r * ψ0 s)
    (hψn : ∀ r, ‖ψ0 r‖ = 1) (hnt : ∃ y, ψ0 y ≠ 1) (ι : Type) [Fintype ι] :
    ∃ μ : Measure (ι → Fv F v ⊗[F] E), SelfDual μ (fun x y => ψ0 (trP v ι x y)) :=
  exists_selfDual_measure v (trP v ι) ψ0 hψc hψa hψn hnt (localTracePairing_add_left v ι) (localTracePairing_smul_left v ι) (localTracePairing_comm v ι)
    (continuous_localTracePairing v ι) (dualAt_trP v ι)
end PI.SelfDualBridge.W
