-- Prove2me | solution 1 for LateralTheory.EtaleFoundations.conePf.shiftA
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T21:32:12.342037+00:00
-- url     : https://prove2.me/submissions/735dd0c0-db71-4b69-b7e1-9c5e3c3d90b6

import Definitions.hex_20.hex_e3.Def_Development_EtaleCohomology_TateTwists_EtaleTensorPreservesQuasiIsoOfAcyclicAndCone
import Definitions.hex_95.hex_1a.Def_Development_EtaleCohomology_TateTwists_conePf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open LateralTheory LateralTheory.EtaleFoundations LateralTheory.EtaleFoundations.conePf
noncomputable section
open scoped TensorProduct DirectSum
variable {R : Type} [CommRing R]
variable {I I' J T T' : Cx R} (τ : Pair I J T) (τ' : Pair I' J T') (f : I ⟶ I') (u : T ⟶ T')
namespace LateralTheory.EtaleFoundations.conePf
theorem _root_.solution (U : Scheme.{0}) (q1 q2 w : ℤ) (hq : q1 + q2 = w + 1) (k : ℤ) (hk : k = q1) (h1 : k + q2 = w + 1)
    (h2 : q1 - 1 + 1 = k) (h3 : q1 + -1 = q1 - 1) (a : Sec (I.X q1) U) (b : Sec (J.X q2) U) :
    τ.mul U k q2 (w + 1) h1 (Sec.map ((mappingCone.fst f).1.v (q1 - 1) k h2) (Sec.map ((mappingCone.inl f).v q1 (q1 - 1) h3) a)) b =
      τ.mul U q1 q2 (w + 1) hq a b := by
  subst hk
  rw [← sm_comp, mappingCone.inl_v_fst_v, sm_id]
end LateralTheory.EtaleFoundations.conePf
