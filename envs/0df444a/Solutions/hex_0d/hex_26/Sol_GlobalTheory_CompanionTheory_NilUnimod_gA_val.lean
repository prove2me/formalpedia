-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.NilUnimod.gA_val
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T23:47:38.070939+00:00
-- url     : https://prove2.me/submissions/427e6073-d98b-4a05-9542-d5238d9b40ab

import Mathlib
import Definitions.hex_73.hex_47.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_SymZeroCommFrame
import Definitions.hex_01.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_QuotientIntegrationFormulaDiscreteSubgroupLeft
import Definitions.hex_b9.hex_ad.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConjMemNilSet

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Topology Filter
open scoped NNReal ENNReal Pointwise
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.NilUnimod
open PositivityTheory.RgTw (Mat G)
open PositivityTheory.RgBcC (nilSet)
variable {n : ℕ}
namespace GlobalTheory.CompanionTheory.NilUnimod
theorem _root_.solution {P Q R : Mat n} (h : Tri P Q R) (t : ℂˣ) :
    (gA h t).val = aM P Q R t (t⁻¹ : ℂˣ) := rfl
end GlobalTheory.CompanionTheory.NilUnimod
