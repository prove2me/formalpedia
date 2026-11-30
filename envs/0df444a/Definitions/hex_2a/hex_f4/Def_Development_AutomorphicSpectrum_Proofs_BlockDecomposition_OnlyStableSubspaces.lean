-- Prove2me | Definitions.hex_2a.hex_f4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OnlyStableSubspaces
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OnlyStableSubspaces
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-28T16:26:40.754466+00:00
-- url     : https://prove2.me/theorems/2af461f6-a4cb-51e1-a953-297573db6bab
-- title:
--   Only Stable Subspaces
-- statement:
--   Definitions and structural lemmas for Only Stable Subspaces, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/OnlyStableSubspaces.lean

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
open Matrix PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.D1
open NumberField IsDedekindDomain
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC PositivityTheory.Rg.Tf.Loc
namespace GlobalTheory.CompanionTheory.OnlyStab
section Core
variable {K : Type} [Field K] {n : ℕ}
end Core
section Global
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
end Global
end GlobalTheory.CompanionTheory.OnlyStab


