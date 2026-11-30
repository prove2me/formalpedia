-- Prove2me | Definitions.hex_c4.hex_71.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EllipticTermOfIsotropic
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EllipticTermOfIsotropic
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-28T16:22:10.699373+00:00
-- url     : https://prove2.me/theorems/c471ccb8-7de3-5962-a65c-d9294445fa33
-- title:
--   Elliptic Term Of Isotropic
-- statement:
--   Definitions and structural lemmas for Elliptic Term Of Isotropic, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/EllipticTermOfIsotropic.lean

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
open Polynomial NumberField
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC PositivityTheory.Rg.Tf.Loc
noncomputable section
namespace GlobalTheory.CompanionTheory.EllIso
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
end GlobalTheory.CompanionTheory.EllIso
end


