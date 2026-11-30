-- Prove2me | Definitions.hex_f0.hex_42.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CompactOrbits_NilpotentOrbits_OrbitIntegrals_ModulusInduction_IsClosedGzS
-- name    : Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CompactOrbits_NilpotentOrbits_OrbitIntegrals_ModulusInduction_IsClosedGzS
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-29T07:52:59.603634+00:00
-- url     : https://prove2.me/theorems/f042e019-4a15-58c3-ae7d-0ad5b0b21243
-- title:
--   Is Closed Gz S
-- statement:
--   Definitions and structural lemmas for Is Closed Gz S, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/CompactOrbits/NilpotentOrbits/OrbitIntegrals/ModulusInduction/IsClosedGzS.lean

import Definitions.hex_4b.hex_fa.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CompactOrbits_NilpotentOrbits_OrbitIntegrals_ZNClosed
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GroundTheory.Automorphic.Whittaker
namespace PositivityTheory.RgUd.T.Nil.Orb.BStep
open PositivityTheory.RgUd.T PositivityTheory.RgUd.T.Nil PositivityTheory.RgUd.T.Nil.Orb
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {n : ℕ}
def SpT (k : Type) [Field k] (n : ℕ) : Type := Sp k n
instance : TopologicalSpace (SpT k n) := inferInstanceAs (TopologicalSpace (Sp k n))
instance actGL : MulAction (GL (Fin n) k) (SpT k n) where
  smul g p := (act g p : Sp k n)
  one_smul := act_one (k := k)
  mul_smul := act_mul (k := k)
end PositivityTheory.RgUd.T.Nil.Orb.BStep


