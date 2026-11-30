-- Prove2me | Definitions.hex_69.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AevalEqZeroOfDvd
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AevalEqZeroOfDvd
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-27T11:48:01.33213+00:00
-- url     : https://prove2.me/theorems/69ced292-f9b5-4584-b2b8-98c1a9a5cf87
-- title:
--   Aeval Eq Zero Of Dvd
-- statement:
--   Definitions and structural lemmas for Aeval Eq Zero Of Dvd, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/AevalEqZeroOfDvd.lean

import Mathlib
import Definitions.hex_c5.hex_73.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_FiniteCocycles
import Definitions.hex_86.hex_9b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_MatMapTmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open TensorProduct Polynomial IsLocalRing GlobalTheory.Pat
namespace GlobalTheory.LagIdem
variable {R E ι : Type} [CommRing R] [Ring E] [Algebra R E] [Fintype ι] [DecidableEq ι]
noncomputable def lagPoly (a : ι → R) (i : ι) : R[X] :=
  C (Ring.inverse (∏ j ∈ Finset.univ.erase i, (a i - a j))) *
    ∏ j ∈ Finset.univ.erase i, (X - C (a j))
end GlobalTheory.LagIdem


