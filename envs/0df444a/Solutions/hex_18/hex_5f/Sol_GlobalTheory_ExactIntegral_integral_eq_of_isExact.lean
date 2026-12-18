-- Prove2me | solution 1 for GlobalTheory.ExactIntegral.integral_eq_of_isExact
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-18T11:08:05.138308+00:00
-- url     : https://prove2.me/submissions/c21ad004-170d-4d5b-ba41-51e557d4a771

import Mathlib
import Definitions.hex_0c.hex_a3.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsL2OnDiagonalOfIsL2Metric_5bf3b6f86442b8ac
import Definitions.hex_8e.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralSubOfIsForm
import Definitions.hex_04.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFormOneAddMulSmul
import Definitions.hex_93.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolAtlasIsFormDelDbarSmooth
import Definitions.hex_c3.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralDelDbarZeroStatement
import Definitions.hex_85.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralEqOfExactRealFormCurve
import Theorems.hex_79.hex_87.Thm_GlobalTheory_AffineThickening_Lifts_sub_zero
import Theorems.hex_ee.hex_39.Thm_GlobalTheory_CxForm_HolAtlas_integral_sub_of_isForm
import Theorems.hex_a9.hex_a6.Thm_GlobalTheory_CxForm_HolAtlas_isForm_algebra
import Theorems.hex_9e.hex_75.Thm_GlobalTheory_CxForm_HolAtlas_isForm_del_dbar
import Theorems.hex_71.hex_52.Thm_GlobalTheory_CxForm_isForm_del_dbar
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_79.hex_0e.Thm_GlobalTheory_PullInt_alg
import Theorems.hex_fc.hex_3d.Thm_GlobalTheory_T_integral_del_dbar_zero
import Theorems.hex_4a.hex_18.Thm_GlobalTheory_ThetaMul_alg
import Theorems.hex_03.hex_15.Thm_GlobalTheory_UU_SymSec_alg
import Theorems.hex_75.hex_4b.Thm_GlobalTheory_WCub_alg
import Theorems.hex_51.hex_8c.Thm_GlobalTheory_ZJ_TestNorm_IsRigNorm_integral
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Set Matrix MeasureTheory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.CxPts GlobalTheory.ArInt
open GlobalTheory.CxForm (IsRegVar HolAtlas)
open GlobalTheory
open GlobalTheory GlobalTheory.ExactIntegral
namespace GlobalTheory.ExactIntegral
theorem _root_.solution {M : Type} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M] [CompactSpace M]
    [MeasurableSpace M] [BorelSpace M] {n : ℕ} (A : HolAtlas M n) (α β : A.Fld) (hα : A.IsForm α)
    (h : A.IsExact (α - β)) : A.integral α = A.integral β := by
  obtain ⟨u, w, hu, hw, e⟩ := h
  have alg := (HolAtlas.isForm_algebra M n A).2
  have hdu : A.IsForm (A.del u) := (A.isForm_del_dbar hu).1
  have hdw : A.IsForm (A.dbar w) := (A.isForm_del_dbar hw).2
  have h1 : A.IsForm (α - A.del u) := by
    have := (alg 0 _ _ hα (alg (-1) _ _ hdu hdu).2.2).1
    rwa [neg_one_smul, ← sub_eq_add_neg] at this
  have eβ : β = α - A.del u - A.dbar w := by
    rw [sub_sub, ← e, sub_sub_cancel]
  rw [eβ, HolAtlas.integral_sub_of_isForm A _ _ h1 hdw, HolAtlas.integral_sub_of_isForm A _ _ hα hdu,
    (GlobalTheory.T.integral_del_dbar_zero M n A u hu).1, (GlobalTheory.T.integral_del_dbar_zero M n A w hw).2, sub_zero, sub_zero]
end GlobalTheory.ExactIntegral
