-- Prove2me | solution 1 for GlobalTheory.DiagLiftFix.isSBHalf_dualLat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T03:40:16.297743+00:00
-- url     : https://prove2.me/submissions/d096a2c7-cdb0-4b23-b089-a2083d6b6dcc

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
import Theorems.hex_fe.hex_e9.Thm_GlobalTheory_DiagLiftFix_smul_eq_of_half
import Theorems.hex_06.hex_7e.Thm_GlobalTheory_DiagLiftFix_half_of_smul_eq
import Theorems.hex_8a.hex_3c.Thm_GlobalTheory_DiagLiftFix_mem_dualLat_half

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
open GlobalTheory.PlaceModel GlobalTheory.PlaceDatum GlobalTheory.SplitHecke
variable {D : D7} {S T : HSp D}
variable {ψ : AddChar (AF D.host.F) ℂ} {a : AE D} {Λ : AddSubgroup (WO S T)}
namespace GlobalTheory.DiagLiftFix
theorem _root_.solution (hc : a * cA D a = 0) (Φ : WO S T → ℂ) :
    IsSBHalf a (dualLat ψ a Λ) Φ ↔ IsSBHalf a Λ Φ := by
  have hk : ∀ (k : ℕ) (t : WO S T), IsHalf a t → IsHalf a (k • t) := fun k t ht =>
    half_of_smul_eq (by rw [smul_comm, smul_eq_of_half ht])
  unfold IsSBHalf
  constructor
  · rintro ⟨h1, k, hk0, h2, h3⟩
    exact ⟨h1, k, hk0, fun u hu hh t => h2 u ((mem_dualLat_half hc hh).2 hu) hh t,
      fun t ht => (mem_dualLat_half hc (hk k t (h1 t ht))).1 (h3 t ht)⟩
  · rintro ⟨h1, k, hk0, h2, h3⟩
    exact ⟨h1, k, hk0, fun u hu hh t => h2 u ((mem_dualLat_half hc hh).1 hu) hh t,
      fun t ht => (mem_dualLat_half hc (hk k t (h1 t ht))).2 (h3 t ht)⟩
end GlobalTheory.DiagLiftFix
