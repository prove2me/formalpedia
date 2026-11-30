-- Prove2me | solution 1 for GroundTheory.Global.pushField_gaussX
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T13:54:59.43787+00:00
-- url     : https://prove2.me/submissions/e37897f1-0d7e-4306-b91f-5add153358fa

import Mathlib
import Definitions.hex_08.hex_cc.Def_GroundTheory_GlobalFields_ComplexMultiplication_ReductionEval
import Definitions.hex_d2.hex_9d.Def_GroundTheory_GlobalFields_ComplexMultiplication_RespectsAddUniversal
import Definitions.hex_9d.hex_27.Def_GroundTheory_GlobalFields_ComplexMultiplication_BaseChange
import Definitions.hex_ff.hex_a9.Def_GroundTheory_GlobalFields_ComplexMultiplication_ReductionRespectsAdd
import Theorems.hex_97.hex_20.Thm_GroundTheory_Global_ffCongr_genX
import Theorems.hex_9c.hex_36.Thm_GroundTheory_Global_ffMap_genX
import Theorems.hex_a8.hex_8e.Thm_GroundTheory_Global_gaussResidue_gaussX


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Global
noncomputable section
open IsLocalRing Polynomial WeierstrassCurve.Affine GroundTheory.Arith.Abelian
open scoped Polynomial.Bivariate
variable {𝒪 : Type*} [CommRing 𝒪] [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪]
  (W : WeierstrassCurve 𝒪)
namespace GroundTheory.Global
theorem _root_.solution :
    pushField W (residue _ (gaussX (gaussCurve W W))) = genX _ := by
  rw [pushField, RingHom.comp_apply, RingHom.comp_apply, gaussResidue_gaussX, ffMap_genX]
  exact ffCongr_genX _
end GroundTheory.Global
