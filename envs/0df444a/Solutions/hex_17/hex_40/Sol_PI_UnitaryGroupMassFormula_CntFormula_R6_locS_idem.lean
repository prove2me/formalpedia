-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.CntFormula.R6.locS_idem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T12:26:45.381745+00:00
-- url     : https://prove2.me/submissions/e5090cc3-3860-417c-8c97-7a12b6197ed1

import Mathlib
import Definitions.hex_7b.hex_43.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_DifferentIdealPowers
import Definitions.hex_2e.hex_a4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_SplitPrimeCounts_LsSetresInt
import Definitions.hex_16.hex_dc.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_DifferentIdealPowersEqInv
import Theorems.hex_76.hex_f3.Thm_PI_UnitaryGroupMassFormula_CntFormula_R6_le_locS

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
variable {R W : Type*} [CommRing R] [AddCommGroup W] [Module R W]
namespace PI.UnitaryGroupMassFormula.CntFormula.R6
theorem _root_.solution (S : Submonoid R) (L : Submodule R W) :
    Formalism.HermitianLatticesTheory.locS S (Formalism.HermitianLatticesTheory.locS S L) = Formalism.HermitianLatticesTheory.locS S L := by
  apply le_antisymm
  · rintro x ⟨s, hs, t, ht, hx⟩
    refine ⟨t * s, S.mul_mem ht hs, ?_⟩
    rw [mul_smul]
    exact hx
  · exact le_locS S _
end PI.UnitaryGroupMassFormula.CntFormula.R6
