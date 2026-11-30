-- Prove2me | Definitions.hex_28.hex_9a.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CompactOrbits_NilpotentOrbits_FourierTransforms_IsSemisimpleRing
-- name    : Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CompactOrbits_NilpotentOrbits_FourierTransforms_IsSemisimpleRing
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-29T07:50:11.353392+00:00
-- url     : https://prove2.me/theorems/289a249f-6477-5937-9014-ae8c91445af9
-- title:
--   Is Semisimple Ring
-- statement:
--   Definitions and structural lemmas for Is Semisimple Ring, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/CompactOrbits/NilpotentOrbits/FourierTransforms/IsSemisimpleRing.lean

import Definitions.hex_28.hex_5a.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CompactOrbits_NilpotentOrbits_FourierTransforms_CompP
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GroundTheory.Automorphic.Whittaker GlobalTheory.SplitWeil
namespace PositivityTheory.RgUd.T.Nil.Four.Alg
open PositivityTheory.RgUd.T PositivityTheory.RgUd.T.Nil PositivityTheory.RgUd.T.Nil.Four
variable {k : Type} [Field k] {n : ℕ}
abbrev ZV (_Z : Subalgebra k (Matrix (Fin n) (Fin n) k)) : Type := Fin n → k
instance (Z : Subalgebra k (Matrix (Fin n) (Fin n) k)) : Module Z (ZV Z) where
  smul z v := (z : Matrix (Fin n) (Fin n) k) *ᵥ (v : Fin n → k)
  one_smul v := Matrix.one_mulVec (v : Fin n → k)
  mul_smul a b v := (Matrix.mulVec_mulVec (v : Fin n → k) _ _).symm
  smul_zero a := Matrix.mulVec_zero _
  smul_add a u v := Matrix.mulVec_add _ (u : Fin n → k) v
  add_smul a b v := Matrix.add_mulVec _ _ (v : Fin n → k)
  zero_smul v := Matrix.zero_mulVec (v : Fin n → k)
abbrev zComm (Z : Subalgebra k (Matrix (Fin n) (Fin n) k)) (hZ : CR Z) : CommRing Z :=
  { (inferInstance : Ring Z) with mul_comm := fun a b => Subtype.ext (hZ.1 _ a.2 _ b.2) }
end PositivityTheory.RgUd.T.Nil.Four.Alg


