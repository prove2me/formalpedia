-- Prove2me | solution 1 for PI.TermAttrConst.UnitaryGroupMassFormula.gp_locP_sub_E
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T15:58:36.30074+00:00
-- url     : https://prove2.me/submissions/7871ac17-5aa3-435f-8410-7abe49435119

import Mathlib
import Definitions.hex_4e.hex_5f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_TermAttractorConstant_LocPBLatTransport
import Definitions.hex_1d.hex_13.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_TermAttractorConstant_GpLocPSubE
import Theorems.hex_d4.hex_16.Thm_PI_TermAttrConst_UnitaryGroupMassFormula_gp_ne_zero
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_8b.hex_6c.Thm_PI_TermAttrConst_UnitaryGroupMassFormula_mem_localization_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open PI PI.TermAttrConst PI.TermAttrConst.UnitaryGroupMassFormula
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.TermDef PI.DCRelEquiv PI.DCRelEquiv.UnitaryGroupMassFormula
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ}
variable (p : Ideal (𝓞 E)) [p.IsPrime]
namespace PI.TermAttrConst.UnitaryGroupMassFormula
theorem _root_.solution {L : Submodule (𝓞 E) S.V} {U : Submodule E S.V} (hL : ∀ w ∈ L, w ∈ U) {v : S.V}
    (hv : v ∈ Formalism.HermitianLatticesTheory.localization₂ p L) : v ∈ U := by
  obtain ⟨s, hs, hv⟩ := (mem_localization_iff p L v).1 hv
  have h1 := hL _ hv
  rw [gp_osmul] at h1
  have h2 := U.smul_mem (algebraMap (𝓞 E) E s)⁻¹ h1
  rwa [smul_smul, inv_mul_cancel₀ (gp_ne_zero p hs), one_smul] at h2
end PI.TermAttrConst.UnitaryGroupMassFormula
