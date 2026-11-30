-- Prove2me | solution 1 for PsiCondAllPf.exists_diff_not_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T16:10:21.898243+00:00
-- url     : https://prove2.me/submissions/adb1d906-1434-43af-8c42-962777dcfbce

import Mathlib
import Definitions.hex_e7.hex_5a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_TypedLoc
import Definitions.hex_a1.hex_7e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdelicClassFiniteness_DictRing
import Definitions.hex_d2.hex_7d.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_EmbeddingTraceSumAlt_NormUnitsOfCalculation
import Definitions.hex_67.hex_d0.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_PsiCondAll

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct nonZeroDivisors
open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum Formalism.MainNotions.S
open PsiCondAllPf
variable {F : Type} [Field F] [NumberField F]
namespace PsiCondAllPf
theorem _root_.solution (v : HeightOneSpectrum (𝓞 F)) (hun : Algebra.IsUnramifiedAt ℤ v.asIdeal) :
    ∃ d ∈ differentIdeal ℤ (𝓞 F), d ∉ v.asIdeal := by
  have h1 : ¬ v.asIdeal ∣ differentIdeal ℤ (𝓞 F) := (not_dvd_differentIdeal_iff).2 hun
  rw [Ideal.dvd_iff_le] at h1
  exact SetLike.not_le_iff_exists.1 h1
end PsiCondAllPf
