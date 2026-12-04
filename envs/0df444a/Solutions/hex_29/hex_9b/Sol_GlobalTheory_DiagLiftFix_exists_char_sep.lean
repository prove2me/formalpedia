-- Prove2me | solution 1 for GlobalTheory.DiagLiftFix.exists_char_sep
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T18:24:09.972+00:00
-- url     : https://prove2.me/submissions/0a48474e-f9ec-479a-ac4a-3148bfd1cbf2

import Mathlib
import Definitions.hex_04.hex_0e.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_DiagonalPaddingLift
import Definitions.hex_be.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_WeilRepThetaDatumHalfEqSmul
import Definitions.hex_81.hex_60.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SchrodingerIntertwinerSchwartzBruhatIsTheta
import Definitions.hex_4d.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MemCompletedHomLatticeIffFrameStabiliserAction
import Definitions.hex_5b.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FrameMatrixMovedHomIntegralReduction
import Definitions.hex_4d.hex_72.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TypePlacesLocalDatumBlockTriangularLaw
import Definitions.hex_9c.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TameHeckeIntegralUnitsEqResidueCharProduct
import Definitions.hex_0d.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HeckeCharTrivialOnIdempotentIntegralUnits
import Definitions.hex_17.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LevelHyperspecialTrivialCharacterSplitsOffPlaces
import Definitions.hex_e8.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PadOneMemSecondBlockTriangular
import Theorems.hex_78.hex_76.Thm_ReciprocityTheory_ChartRestriction_G_I2_IsU_eq_zero_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Lev Formalism.IndefR.Datum
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.DiagLiftFix
namespace GlobalTheory.DiagLiftFix
theorem _root_.solution {G : Type} [AddCommGroup G] (L : AddSubgroup G) [Finite (G ⧸ L)] {y : G} (hy : y ∉ L) :
    ∃ χ : AddChar G ℂ, (∀ l ∈ L, χ l = 1) ∧ χ y ≠ 1 := by
  have hq : (QuotientAddGroup.mk y : G ⧸ L) ≠ 0 := by
    rwa [Ne, QuotientAddGroup.eq_zero_iff]
  obtain ⟨ψ, hψ⟩ := AddChar.exists_apply_ne_zero.2 hq
  refine ⟨ψ.compAddMonoidHom (QuotientAddGroup.mk' L), fun l hl => ?_, hψ⟩
  show ψ (QuotientAddGroup.mk' L l) = 1
  rw [QuotientAddGroup.mk'_apply, (QuotientAddGroup.eq_zero_iff l).2 hl, AddChar.map_zero_eq_one]
end GlobalTheory.DiagLiftFix
