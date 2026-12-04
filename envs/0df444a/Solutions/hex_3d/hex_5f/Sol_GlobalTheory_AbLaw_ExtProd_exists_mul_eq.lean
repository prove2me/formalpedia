-- Prove2me | solution 1 for GlobalTheory.AbLaw.ExtProd.exists_mul_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T09:37:17.25257+00:00
-- url     : https://prove2.me/submissions/a468ce26-8163-4d16-bda4-11ba0e710ecb

import Mathlib
import Definitions.hex_33.hex_3a.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_IsScalarTowerOfAlgebraMapEq
import Definitions.hex_57.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_ExistsAwayFracOfMemHomLoc
import Definitions.hex_df.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_CubeTotalComplexAcyclicOfSlicesInductionOnCard
import Definitions.hex_cf.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_IsLocalizedModuleResBasicOpenOfQcqs
import Definitions.hex_01.hex_72.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsSecOnRTensorEquiv
import Theorems.hex_af.hex_08.Thm_GlobalTheory_AbLaw_SecOnR_chart_apply
import Theorems.hex_c3.hex_f2.Thm_GlobalTheory_AbLaw_SecOn_chart_apply
import Theorems.hex_39.hex_96.Thm_GlobalTheory_AbLaw_isLB_tw
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_b2.hex_e9.Thm_ReciprocityTheory_ChartRestriction_G_DVR_rs_rs


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry DirectSum TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.AbLaw
noncomputable section
open GlobalTheory GlobalTheory.AbLaw GlobalTheory.AbLaw.ExtProd
open GlobalTheory.LB GlobalTheory.AbLaw.SecOn
variable {X : Scheme.{0}} {M H : LB X} {V W : X.Opens}
namespace GlobalTheory.AbLaw.ExtProd
theorem _root_.solution (hM : M.IsLB) (hH : H.IsLB) (p : M.ι) (k : H.ι) (hp : V ≤ M.U p)
    (hk : V ≤ H.U k) (x : SecOn (tw M H 1) V) : ∃ s t, mul s t = x := by
  have hT := isLB_tw hM hH 1
  have hpk : V ≤ (tw M H 1).U (p, k) := le_inf hp hk
  have key (s : SecOn M V) (t : SecOn H V) :
      chart hT (p, k) hpk (mul s t) = chart hM p hp s * chart hH k hk t := by
    change rs X (le_inf le_rfl (le_inf hp hk)) (twCoord (mul s t) p k) = _
    rw [twCoord_mul, map_mul, rs_rs, rs_rs, chart_apply, chart_apply]
  refine ⟨(chart hM p hp).symm (chart hT (p, k) hpk x), (chart hH k hk).symm 1,
    (chart hT (p, k) hpk).injective ?_⟩
  rw [key, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply, _root_.mul_one]
end GlobalTheory.AbLaw.ExtProd
