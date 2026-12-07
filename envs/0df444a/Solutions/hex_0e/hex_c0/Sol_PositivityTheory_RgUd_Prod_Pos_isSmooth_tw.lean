-- Prove2me | solution 1 for PositivityTheory.RgUd.Prod.Pos.isSmooth_tw
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T21:16:03.765484+00:00
-- url     : https://prove2.me/submissions/2dcc1200-8080-47d8-8ef0-2a8fb154c0fe

import Definitions.hex_e8.hex_f4.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CentralProducts_TopProdD
import Definitions.hex_39.hex_05.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LeibnizOrderOfExactSequences
import Definitions.hex_b9.hex_e9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsSmoothIterPhi
import Definitions.hex_76.hex_19.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NonemptyEquivMultiProdOne
import Definitions.hex_1e.hex_d7.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_BernsteinZelevinskyGL_TopAdm
import Definitions.hex_97.hex_8e.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CentralProducts_PositiveProducts_NontrivialOfNeBot
import Theorems.hex_4e.hex_92.Thm_GlobalTheory_CompanionTheory_LeibOrd_Chain_tw
import Theorems.hex_e2.hex_0e.Thm_GlobalTheory_LocGL_IsSpeh_tw
import Theorems.hex_64.hex_05.Thm_GlobalTheory_SmGL_isSmooth_twist


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL GlobalTheory.BZMir GlobalTheory.BZMir.Leib
open PositivityTheory PositivityTheory.RgUd PositivityTheory.RgUd.Prod PositivityTheory.RgUd.Prod.Pos
set_option linter.unusedSectionVars false
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace PositivityTheory.RgUd.Prod.Pos
theorem _root_.solution {m : ℕ} {A : GRep k m} (h : IsSmooth A.ρ) (s : ℝ) : IsSmooth (A.tw s).ρ :=
  isSmooth_twist h (IsSmoothChar.detChar (isSmoothChar_absPow (k := k) _))
end PositivityTheory.RgUd.Prod.Pos
