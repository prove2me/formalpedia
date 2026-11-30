-- Prove2me | Definitions.hex_0f.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GaloisUniformizerRingStable
-- name    : Development_AbelianVarietyTheory_Proofs_FoundationProofs_GaloisUniformizerRingStable
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-27T18:19:30.102357+00:00
-- url     : https://prove2.me/theorems/0f6ada5c-f89d-493c-8a0a-f8dcc50c3373
-- title:
--   Galois Uniformizer Ring Stable
-- statement:
--   Definitions and structural lemmas for Galois Uniformizer Ring Stable, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/GaloisUniformizerRingStable.lean

import Mathlib
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_6d.hex_12.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_SelmerWindowSums
import Definitions.hex_cb.hex_96.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FinrankCyclotomicExtAndCyclotomicCharSurjective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.RingAsStable
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N TensorProduct
section General
variable {R : Type} [CommRing R]
def adicHull (C : Subring R) (π : R) : Subring R :=
  ⨅ m : ℕ, (C.map (Ideal.Quotient.mk (Ideal.span {π ^ m}))).comap
    (Ideal.Quotient.mk (Ideal.span {π ^ m}))
end General
end GlobalTheory.RingAsStable


