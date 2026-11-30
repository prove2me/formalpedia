-- Prove2me | solution 1 for LateralTheory.EtaleFoundations.sec_map_dd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T19:38:11.512811+00:00
-- url     : https://prove2.me/submissions/071be546-e4f5-41f8-8cfb-4a30dc86283d

import Definitions.hex_c0.hex_d0.Def_Development_EtaleCohomology_TateTwists_EtaleTensorComplexExistsOfSheafTensorComplex
import Definitions.hex_44.hex_bf.Def_Development_EtaleCohomology_TateTwists_EtaleSheafTensorComplexExists

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open scoped TensorProduct DirectSum
noncomputable section
open LateralTheory LateralTheory.EtaleFoundations
variable {R : Type} [CommRing R]
namespace LateralTheory.EtaleFoundations
theorem _root_.solution (I : Cx R) (i j k : ℤ) {U : Scheme.{0}} (a : Sec (I.X i) U) :
    Sec.map (I.d j k) (Sec.map (I.d i j) a) = 0 := by
  change ((I.d i j ≫ I.d j k).hom.app (op U)).hom a = 0
  rw [HomologicalComplex.d_comp_d]; rfl
end LateralTheory.EtaleFoundations
