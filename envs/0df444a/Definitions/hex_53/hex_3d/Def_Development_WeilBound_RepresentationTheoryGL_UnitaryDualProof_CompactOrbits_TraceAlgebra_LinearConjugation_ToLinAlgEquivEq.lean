-- Prove2me | Definitions.hex_53.hex_3d.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CompactOrbits_TraceAlgebra_LinearConjugation_ToLinAlgEquivEq
-- name    : Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CompactOrbits_TraceAlgebra_LinearConjugation_ToLinAlgEquivEq
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-29T07:38:52.984292+00:00
-- url     : https://prove2.me/theorems/533db939-7a4f-580e-a8e8-d00f46c2d527
-- title:
--   To Lin Alg Equiv Eq
-- statement:
--   Definitions and structural lemmas for To Lin Alg Equiv Eq, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/CompactOrbits/TraceAlgebra/LinearConjugation/ToLinAlgEquivEq.lean

import Definitions.hex_d0.hex_a2.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CompactOrbits_TraceAlgebra_IsoOfTrace
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Polynomial
namespace PositivityTheory.RgUd.T.Alg.Conj2
open PositivityTheory.RgUd.T PositivityTheory.RgUd.T.Alg
variable {k : Type} [Field k] [CharZero k] {n : ℕ}
def SS (a : Matrix (Fin n) (Fin n) k) : Prop := Module.End.IsSemisimple (Matrix.toLin' a)
end PositivityTheory.RgUd.T.Alg.Conj2


