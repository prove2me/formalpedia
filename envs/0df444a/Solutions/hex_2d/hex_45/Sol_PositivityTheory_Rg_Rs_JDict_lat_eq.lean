-- Prove2me | solution 1 for PositivityTheory.Rg.Rs.JDict.lat_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T01:48:49.869403+00:00
-- url     : https://prove2.me/submissions/915f4ade-ab81-4d28-b011-9adbbadc62b4

import Definitions.hex_ee.hex_1f.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_ExponentialNegativity_ExpNegGlue
import Definitions.hex_e3.hex_83.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IdeleModuleDetDiagUnitsPosIdele
import Definitions.hex_cf.hex_7d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsLeftInvariantOfIsAutForm
import Definitions.hex_07.hex_81.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsAddHaarMeasureUnipMeasure
import Definitions.hex_f1.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_LcscAdelicUnitaryGroup
import Definitions.hex_4c.hex_3f.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_ExponentialNegativity_NormalisedExistence_ExistsNormed
import Theorems.hex_86.hex_ee.Thm_PositivityTheory_Rg_Rs_JDict_tor_const

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC
open GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm GroundTheory.Automorphic.Reduction
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Rs PositivityTheory.Rg.Rs.JDict
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E]
namespace PositivityTheory.Rg.Rs.JDict
theorem _root_.solution (N : ℕ) : latticeGL E N = An.lat E N := by
  unfold latticeGL An.lat
  rw [tor_const]
  rfl
end PositivityTheory.Rg.Rs.JDict
