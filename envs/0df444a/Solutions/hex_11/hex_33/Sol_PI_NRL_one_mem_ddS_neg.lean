-- Prove2me | solution 1 for PI.NRL.one_mem_ddS_neg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T12:34:43.973228+00:00
-- url     : https://prove2.me/submissions/3fbdf70b-8aae-46af-8dea-081d63c13bab

import Mathlib
import Definitions.hex_51.hex_60.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_TermDef
import Definitions.hex_94.hex_f4.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_NormRepresentationLift_DiffIdealNeBot
import Theorems.hex_4c.hex_dd.Thm_PI_NRL_diffIdeal_ne_bot
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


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
open PI PI.NRL
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace PI.NRL
theorem _root_.solution (D : D7) (m : ℕ) :
    (1 : D.host.E) ∈ (ddS D ^ (-(m : ℤ)) : FractionalIdeal (nonZeroDivisors (𝓞 D.host.E)) D.host.E) := by
  have hpow : ddS D ^ m = ((Ideal.map (algebraMap (𝓞 D.host.F) (𝓞 D.host.E))
      (differentIdeal ℤ (𝓞 D.host.F)) ^ m : Ideal (𝓞 D.host.E)) :
        FractionalIdeal (nonZeroDivisors (𝓞 D.host.E)) D.host.E) := by
    rw [ddS, FractionalIdeal.coeIdeal_pow]
  have hI : ddS D ^ m ≠ 0 := by
    rw [hpow, Ne, FractionalIdeal.coeIdeal_eq_zero]
    exact pow_ne_zero _ (diffIdeal_ne_bot D)
  have hle : ddS D ^ m ≤ 1 := by
    rw [hpow]
    exact FractionalIdeal.coeIdeal_le_one
  rw [zpow_neg, zpow_natCast, ← FractionalIdeal.one_le]
  have h1 := FractionalIdeal.inv_anti_mono hI one_ne_zero hle
  rwa [inv_one] at h1
end PI.NRL
