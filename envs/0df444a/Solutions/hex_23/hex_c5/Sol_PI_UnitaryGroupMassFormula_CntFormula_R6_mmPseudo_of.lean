-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.CntFormula.R6.mmPseudo_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T13:26:27.406314+00:00
-- url     : https://prove2.me/submissions/1b0224b7-4be9-490c-89ae-0112c3ee9936

import Mathlib
import Definitions.hex_7b.hex_43.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_DifferentIdealPowers
import Definitions.hex_2e.hex_a4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_SplitPrimeCounts_LsSetresInt
import Definitions.hex_16.hex_dc.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_DifferentIdealPowersEqInv
import Theorems.hex_29.hex_a6.Thm_PI_UnitaryGroupMassFormula_CntFormula_R6_iInf_localization_eq
import Theorems.hex_5b.hex_d9.Thm_PI_UnitaryGroupMassFormula_CntFormula_R6_loc_g
import Theorems.hex_a8.hex_e5.Thm_PI_UnitaryGroupMassFormula_CntFormula_R6_loc_ng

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
open Classical
namespace PI.UnitaryGroupMassFormula.CntFormula.R6
theorem _root_.solution (hg : GDiffPrime) : MMPseudo := by
  intro D u u' _ F0 what₂ _ Z F' _ _ _ _
  have hP : ∀ P : HeightOneSpectrum (𝓞 D.host.E),
      (haveI := P.isPrime
       if ((gS D : ℕ) : 𝓞 D.host.E) ∈ P.asIdeal then Formalism.HermitianLatticesTheory.localization₂ P.asIdeal (MMg D F0 F')
       else Formalism.HermitianLatticesTheory.localization₂ P.asIdeal (UUS D F0 F')) =
      (haveI := P.isPrime
       Formalism.HermitianLatticesTheory.localization₂ P.asIdeal (pbLat (flagDifferenceVectors D F0 F') (Sum.elim (differentIdealPowers D) (differentIdealPowers D)))) := by
    intro P
    split_ifs with h
    · obtain ⟨s, hsJ, hsP⟩ := hg D P h
      exact loc_g D F0 F' P s hsJ hsP
    · exact loc_ng D F0 F' P h
  unfold MMof
  rw [iInf_congr hP]
  exact iInf_localization_eq (NumberField.RingOfIntegers.not_isField D.host.E) _
end PI.UnitaryGroupMassFormula.CntFormula.R6
