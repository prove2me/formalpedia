-- Prove2me | solution 1 for GlobalTheory.ProdUnifSq.sqUnif_ex_append
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-15T22:39:44.286798+00:00
-- url     : https://prove2.me/submissions/75976de6-2d12-4374-b0cd-6066d4a13e5b

import Mathlib
import Definitions.hex_5f.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAHOfIsFactorAH
import Definitions.hex_d1.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsHolomorphicUniformisationPowerThetaKeyDatu
import Definitions.hex_85.hex_80.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProductAbelianUniformization
import Theorems.hex_e0.hex_ba.Thm_GlobalTheory_Ex_OneGen_UnivBasis_ex
import Theorems.hex_d8.hex_02.Thm_GlobalTheory_KeyKa_KoszulEx_Resolves_ex
import Theorems.hex_3d.hex_69.Thm_GlobalTheory_LocLift_HasLifts_lift
import Theorems.hex_5d.hex_b4.Thm_GlobalTheory_Specialise_Specializes_change
import Theorems.hex_20.hex_3d.Thm_GlobalTheory_SqZero_IsAway_lift


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.ProdUnifSq
variable {g : ℕ}
variable (A : Over (Sp ℂ)) [GrpObj A]
namespace GlobalTheory.ProdUnifSq
theorem _root_.solution {L : LB A.left} (u : HolUnif A L g) (x y : Fin g → ℂ) :
    (sqUnif A u).ex (Fin.append x y) = lift (u.ex x) (u.ex y) := by
  change lift (u.ex (halfL g (Fin.append x y))) (u.ex (halfR g (Fin.append x y))) = _
  rw [halfL_append, halfR_append]
end GlobalTheory.ProdUnifSq
