-- Prove2me | Definitions.hex_31.hex_2b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MaxEvenLatticeFlagTransitiveLocal
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MaxEvenLatticeFlagTransitiveLocal
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-04T11:55:20.636594+00:00
-- url     : https://prove2.me/theorems/312b3068-f2d7-57d6-8d5a-f70a37590374
-- title:
--   Max Even Lattice Flag Transitive Local
-- statement:
--   Definitions and structural lemmas for Max Even Lattice Flag Transitive Local, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MaxEvenLatticeFlagTransitiveLocal.lean

import Mathlib
import Definitions.hex_b0.hex_86.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsHermRingRat
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet PositivityTheory.ThKR GlobalTheory.CompanionTheory.KFin
open Formalism.UG (cT)
open scoped TensorProduct
namespace GlobalTheory.CompanionTheory.KFin.Iwasawa
section Abstract
variable {R : Type} [CommRing R] (c : R →+* R) (𝔬 : Subring R)
variable {n r : ℕ}
end Abstract
section Place
end Place
end GlobalTheory.CompanionTheory.KFin.Iwasawa
end


