-- Prove2me | solution 1 for UpperTheory.V.Lit.Geo.norm_euc_sq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-19T00:55:42.40618+00:00
-- url     : https://prove2.me/submissions/8e016d10-d4e2-44f1-849b-b66893f9aaa6

import Definitions.hex_9e.hex_20.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_LieGeometryGrowth_FNonneg
import Definitions.hex_82.hex_07.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_LieGeometryGrowth_NormEucSq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix GlobalTheory.CuspRep GlobalTheory.GKCoh UpperTheory.V.Af GlobalTheory.UnitaryBC UpperTheory.V.Lit.Dr UpperTheory.V.Lit.Bor
open GroundTheory.Automorphic GroundTheory.Automorphic.CuspidalSpectrum
open UpperTheory UpperTheory.V UpperTheory.V.Lit UpperTheory.V.Lit.Geo
variable {E : Type} [Field E] [NumberField E] {a : ℕ}
namespace UpperTheory.V.Lit.Geo
theorem _root_.solution (x : Fin a → Cinf E) : ‖euc x‖ ^ 2 = qf x := by
  rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
  rfl
end UpperTheory.V.Lit.Geo
