-- Prove2me | Definitions.hex_37.hex_a0.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_SliceTensors_PSliceB
-- name    : Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_SliceTensors_PSliceB
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-29T12:32:46.497099+00:00
-- url     : https://prove2.me/theorems/37a029d5-5794-544c-9c62-f553a2e66471
-- title:
--   PSlice B
-- statement:
--   Definitions and structural lemmas for PSlice B, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ResidualSpectrum/SliceTensors/PSliceB.lean

import Definitions.hex_c8.hex_51.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_SliceTensors_BCountable
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField MeasureTheory Set
open scoped NumberField.AdeleRing
open GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
namespace PositivityTheory.Rg.Rs.SliceClasses
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
section Bot
variable {p q : ℕ} {R : Type*} [CommRing R]
abbrev B_low (b : {x : PPos n {p, q} // ¬ IsTop p x} → R) : Matrix (Fin n) (Fin n) R := parEntry (joinPos (r := p) 0 b)
def B_ell (b : {x : PPos n {p, q} // ¬ IsTop p x} → R) (A : UPos n p → R) : UPos n p → R :=
  fun x => (blockEntry A * B_low b) x.1.1 x.1.2
end Bot
end PositivityTheory.Rg.Rs.SliceClasses
end


