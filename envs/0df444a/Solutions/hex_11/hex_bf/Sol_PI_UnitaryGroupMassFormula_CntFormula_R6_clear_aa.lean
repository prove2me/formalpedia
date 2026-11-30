-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.CntFormula.R6.clear_aa
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T12:26:59.532135+00:00
-- url     : https://prove2.me/submissions/f0fd61e4-98b8-4a52-8a52-169696355b5a

import Mathlib
import Definitions.hex_7b.hex_43.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_DifferentIdealPowers
import Definitions.hex_2e.hex_a4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_SplitPrimeCounts_LsSetresInt
import Definitions.hex_16.hex_dc.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_DifferentIdealPowersEqInv
import Theorems.hex_db.hex_2c.Thm_PI_UnitaryGroupMassFormula_CntFormula_R6_differentIdealPowers_eq_inv
import Theorems.hex_62.hex_a8.Thm_PI_UnitaryGroupMassFormula_CntFormula_R6_JdS_pow_ne_zero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.CntLocal Formalism.L2.SG.Pf.Cnt IsDedekindDomain
noncomputable section
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.CntFormula PI.UnitaryGroupMassFormula.CntFormula.R6
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace PI.UnitaryGroupMassFormula.CntFormula.R6
theorem _root_.solution (D : Formalism.BasicNotions.D7) (i : Fin (D.R.rS + 1)) (s : 𝓞 D.host.E) (hs : s ∈ JdS D) :
    ∃ k : ℕ, ∀ c ∈ differentIdealPowers D i, ∃ o : 𝓞 D.host.E, (o : D.host.E) = ((s ^ k : 𝓞 D.host.E) : D.host.E) * c := by
  obtain ⟨k, hk⟩ := differentIdealPowers_eq_inv D i
  refine ⟨k, fun c hc => ?_⟩
  rw [hk, FractionalIdeal.mem_inv_iff (JdS_pow_ne_zero D k)] at hc
  have hsk : ((s ^ k : 𝓞 D.host.E) : D.host.E) ∈
      ((JdS D ^ k : Ideal (𝓞 D.host.E)) : FractionalIdeal (nonZeroDivisors (𝓞 D.host.E)) D.host.E) :=
    (FractionalIdeal.mem_coeIdeal _).2 ⟨s ^ k, Ideal.pow_mem_pow hs k, rfl⟩
  have h1 := hc _ hsk
  rw [mul_comm] at h1
  obtain ⟨o, ho⟩ := (FractionalIdeal.mem_one_iff _).1 h1
  exact ⟨o, ho⟩
end PI.UnitaryGroupMassFormula.CntFormula.R6
