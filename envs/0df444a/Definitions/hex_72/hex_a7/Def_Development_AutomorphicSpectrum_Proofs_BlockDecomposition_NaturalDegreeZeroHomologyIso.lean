-- Prove2me | Definitions.hex_72.hex_a7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NaturalDegreeZeroHomologyIso
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NaturalDegreeZeroHomologyIso
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-03T09:55:36.529269+00:00
-- url     : https://prove2.me/theorems/72a7b880-2a48-5e16-aa44-bb508cda1e05
-- title:
--   Natural Degree Zero Homology Iso
-- statement:
--   Definitions and structural lemmas for Natural Degree Zero Homology Iso, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NaturalDegreeZeroHomologyIso.lean

import Mathlib
import Definitions.hex_d3.hex_ac.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CubeResApply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.CompanionTheory.Hodge.Nerve
namespace GlobalTheory.CompanionTheory.Hodge.DimShift
variable {R : Type} [CommRing R]
def h0ι (K : CochainComplex (ModuleCat.{0} R) ℕ) : K.homology 0 ⟶ K.X 0 :=
  K.isoHomologyπ₀.inv ≫ K.iCycles 0
instance h0ι_mono (K : CochainComplex (ModuleCat.{0} R) ℕ) : Mono (h0ι K) := by
  unfold h0ι
  infer_instance
end GlobalTheory.CompanionTheory.Hodge.DimShift


