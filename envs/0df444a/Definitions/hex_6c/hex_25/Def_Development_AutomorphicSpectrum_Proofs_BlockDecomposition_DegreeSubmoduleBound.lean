-- Prove2me | Definitions.hex_6c.hex_25.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DegreeSubmoduleBound
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DegreeSubmoduleBound
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T16:24:46.477621+00:00
-- url     : https://prove2.me/theorems/6c25a0cc-488c-522b-802b-f433d403b7e1
-- title:
--   Degree Submodule Bound
-- statement:
--   Definitions and structural lemmas for Degree Submodule Bound, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DegreeSubmoduleBound.lean

import Mathlib
import Definitions.hex_e5.hex_f3.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IsotropicMahlerBounds_LogAbsoluteWedges_LogAbsBasic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC PositivityTheory.Rg.Tf.Loc
open PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.D1
namespace GlobalTheory.CompanionTheory.DegreeSubmod
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {n : ℕ}
end GlobalTheory.CompanionTheory.DegreeSubmod
end


