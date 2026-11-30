-- Prove2me | Definitions.hex_5f.hex_cf.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RatVSmul
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RatVSmul
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-29T09:35:08.25818+00:00
-- url     : https://prove2.me/theorems/5fcfad35-a59e-5903-811b-95374e3eba92
-- title:
--   Rat VSmul
-- statement:
--   Definitions and structural lemmas for Rat VSmul, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RatVSmul.lean

import Mathlib
import Definitions.hex_f0.hex_c1.Def_Development_WeilBound_RepresentationTheoryGL_EisensteinSeries_SiegelEisensteinHalfPlane_MirabolicGenerators_SideUnfold
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix NumberField
open scoped NumberField.AdeleRing
open PositivityTheory.RgEis PositivityTheory.RgEis.MG
namespace GlobalTheory.CompanionTheory.RgEisLines
section Linear
variable {k R : Type} [Field k] [CommRing R] {ι : Type} [Fintype ι] [DecidableEq ι]
end Linear
section Adelic
variable {k : Type} [Field k] [NumberField k] {ι : Type} [Fintype ι] [DecidableEq ι]
end Adelic
end GlobalTheory.CompanionTheory.RgEisLines


