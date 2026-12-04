-- Prove2me | Definitions.hex_b3.hex_0b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsRegEllIffMemEll
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsRegEllIffMemEll
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-04T18:04:52.180754+00:00
-- url     : https://prove2.me/theorems/b30ba0ef-8647-50c6-9262-efd86bf37fba
-- title:
--   Is Reg Ell Iff Mem Ell
-- statement:
--   Definitions and structural lemmas for Is Reg Ell Iff Mem Ell, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IsRegEllIffMemEll.lean

import Mathlib
import Definitions.hex_93.hex_87.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ThetaNormCommutation_LocalComparisonSplitting_GlobalCharacterOfInputs
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix Polynomial
open GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host
open GlobalTheory.BCT PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.G8
namespace GlobalTheory.CompanionTheory.NormPoly
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
end GlobalTheory.CompanionTheory.NormPoly


