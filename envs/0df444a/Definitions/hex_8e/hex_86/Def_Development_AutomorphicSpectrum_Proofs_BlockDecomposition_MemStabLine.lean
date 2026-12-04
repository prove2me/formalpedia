-- Prove2me | Definitions.hex_8e.hex_86.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MemStabLine
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MemStabLine
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-04T10:46:22.678183+00:00
-- url     : https://prove2.me/theorems/8e8659c0-513a-5d78-9d6b-dd5c889cc6e5
-- title:
--   Mem Stab Line
-- statement:
--   Definitions and structural lemmas for Mem Stab Line, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MemStabLine.lean

import Mathlib
import Definitions.hex_f5.hex_78.Def_Development_WeilBound_RepresentationTheoryGL_EisensteinSeries_SiegelEisensteinHalfPlane_SiegelOneDescent_Descend2
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix
open scoped NumberField.AdeleRing
open PositivityTheory.RgEis PositivityTheory.RgEis.So
namespace GlobalTheory.CompanionTheory.EisJ
section Ring
variable {S : Type} [CommRing S] {ι : Type} [Fintype ι] [DecidableEq ι]
end Ring
variable {F E R : Type} [Field F] [NumberField F] [Field E] [Algebra F E] [CommRing R]
  {A : Ad E R} {ν : 𝔸[F] →+* R} {ι : Type} [Fintype ι] [DecidableEq ι] {ε : ℤˣ}
end GlobalTheory.CompanionTheory.EisJ


