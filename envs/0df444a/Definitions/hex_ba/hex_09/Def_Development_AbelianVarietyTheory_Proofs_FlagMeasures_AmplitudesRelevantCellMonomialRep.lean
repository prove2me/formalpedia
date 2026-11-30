-- Prove2me | Definitions.hex_ba.hex_09.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AmplitudesRelevantCellMonomialRep
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_AmplitudesRelevantCellMonomialRep
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-28T14:03:50.207132+00:00
-- url     : https://prove2.me/theorems/ba09d119-b2a1-5281-baec-560c1412451e
-- title:
--   Amplitudes Relevant Cell Monomial Rep
-- statement:
--   Definitions and structural lemmas for Amplitudes Relevant Cell Monomial Rep, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/AmplitudesRelevantCellMonomialRep.lean

import Mathlib
import Definitions.hex_c2.hex_c8.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_OnePlaceKF
import Definitions.hex_09.hex_f7.Def_Development_AbelianVarietyTheory_Definitions_Jets_SumIoPr
import Definitions.hex_83.hex_ba.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LeadMinorK
import Definitions.hex_97.hex_af.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_DegVand
import Definitions.hex_a7.hex_dc.Def_Formalism_LocalRingCardinality_DataTies
import Definitions.hex_cc.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_OrbitalSquareEqHilbertSchmidtNormalisedVector
import Definitions.hex_4f.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsUnipotentHaarMeasureRatioStatement
import Definitions.hex_48.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CutoffComputesBesselQuotientIntegral
import Definitions.hex_4a.hex_8c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BesselNeZeroOfCyclicOrbit
import Definitions.hex_da.hex_5e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SettingConstruction
import Theorems.hex_c8.hex_ad.Thm_Formalism_QuantumDeterminants_hpkFacts
import Theorems.hex_6a.hex_e9.Thm_Formalism_QuantumDeterminants_uHGroup

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.FourierDecayAlt Formalism.QuantumDeterminants Formalism.MainNotions.S Matrix MeasureTheory
open scoped InnerProductSpace ENNReal
namespace GlobalTheory.CellRed
variable {k r : ℕ}
theorem det_Hpk : IsUnit (Hpk k r).det :=
  Matrix.isUnit_det_of_right_inverse (hpkFacts k r).2.1
theorem unit_det {g : MatKR k r} (hg : g ∈ UH (Hpk k r)) : IsUnit g.det :=
  ((uHGroup _ _ det_Hpk).2.2 g hg).1
theorem continuous_lmul (a : MatKR k r) : Continuous (lmulM a : Mt k r → Mt k r) :=
  continuous_const.matrix_mul (continuous_id (X := MatKR k r))
def lmulEquiv {γ : MatKR k r} (hγ : γ ∈ UH (Hpk k r)) : Mt k r ≃ᵐ Mt k r where
  toFun := lmulM γ
  invFun := lmulM γ⁻¹
  left_inv x := Matrix.nonsing_inv_mul_cancel_left γ (Matrix.of x) (unit_det hγ)
  right_inv x := Matrix.mul_nonsing_inv_cancel_left γ (Matrix.of x) (unit_det hγ)
  measurable_toFun := (continuous_lmul γ).measurable
  measurable_invFun := (continuous_lmul γ⁻¹).measurable
end GlobalTheory.CellRed


