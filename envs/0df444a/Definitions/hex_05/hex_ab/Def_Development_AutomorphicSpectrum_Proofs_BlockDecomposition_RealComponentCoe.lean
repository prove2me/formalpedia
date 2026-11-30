-- Prove2me | Definitions.hex_05.hex_ab.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RealComponentCoe
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RealComponentCoe
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-29T09:33:23.753445+00:00
-- url     : https://prove2.me/theorems/05ab7da0-c62b-5a3f-9ef2-69035ac19f0a
-- title:
--   Real Component Coe
-- statement:
--   Definitions and structural lemmas for Real Component Coe, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RealComponentCoe.lean

import Mathlib
import Definitions.hex_e0.hex_41.Def_Development_WeilBound_RepresentationTheoryGL_EisensteinSeries_SiegelEisensteinHalfPlane_UnitTestFunctions_LiftUnit
import Definitions.hex_19.hex_f1.Def_GroundTheory_GlobalFields_TateThesis_EulerFactorsInfinite
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField NumberField.mixedEmbedding NumberField.InfinitePlace GroundTheory.Global GroundTheory.Global.IdeleGroup
namespace GlobalTheory.CompanionTheory.RgEisSign
variable {k : Type} [Field k] [NumberField k]
open scoped Classical in

def even_im_hermitian_sub (ω : HeckeCharacter k) (w : {w : InfinitePlace k // w.IsReal}) : ℕ :=
  if ω.realComponent w.2 (-1) = 1 then 0 else 1
end GlobalTheory.CompanionTheory.RgEisSign


