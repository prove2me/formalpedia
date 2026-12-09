-- Prove2me | solution 1 for GlobalTheory.QPl.PinTest.pin_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-09T00:04:16.573632+00:00
-- url     : https://prove2.me/submissions/2b8e7cc3-0651-4e67-81b9-071c6d517983

import Mathlib
import Definitions.hex_ab.hex_e5.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_CosInj
import Definitions.hex_7b.hex_bf.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ExistsDoubleDescentRanksOneThreeFive
import Definitions.hex_e5.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ToOneSpherical
import Definitions.hex_4b.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IntIndFromCols
import Definitions.hex_95.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnipotentRadicalBasic
import Definitions.hex_8d.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsNatEqMul
import Definitions.hex_6b.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LatticeLocalEqIntegralAlmostAllStatement
import Definitions.hex_5c.hex_af.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_InfiniteQAtOfIs
import Theorems.hex_7e.hex_99.Thm_GlobalTheory_QPl_PinTest_idx_ne_zero
import Theorems.hex_22.hex_e3.Thm_GlobalTheory_QPl_PinTest_wt_ne_zero
import Theorems.hex_30.hex_dc.Thm_Formalism_FourierDecayAlt_P_B4_cast_ne_zero
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_b7.hex_49.Thm_Formalism_FourierDecayAlt_P_LeftDerivativeCurves_Comm_symm
import Theorems.hex_8c.hex_ef.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_trans
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_47.hex_a2.Thm_GlobalTheory_GalTheta_IsTr_trans
import Theorems.hex_41.hex_e0.Thm_GlobalTheory_HeckeParts_CentralRel_symm
import Theorems.hex_5c.hex_cd.Thm_GlobalTheory_NormSum_Pair_eqv
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_9d.hex_cd.Thm_GlobalTheory_StepData_Model_wt_ne_zero
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.Unf GlobalTheory.SplitWeil GlobalTheory.RootEx GlobalTheory.StepData GlobalTheory.SeeSaw GlobalTheory.LocMod ValuativeRel
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.QPl GlobalTheory.QPl.PinTest
open GlobalTheory.QPl.Model
variable {D : D7} {c : Comm D} {v : VCom c} {χ : ℕ → (AE D)ˣ →* Circle}
namespace GlobalTheory.QPl.PinTest
theorem _root_.solution {t : Tup c} {w : VTup t} (h : QPin v w) :
    (∀ j, j + 2 ≤ D.R.m → w.cQ j ≠ 0) ∧ ∀ n hn β, w.εT n hn β ≠ 0 := by
  obtain ⟨F, h⟩ := h
  refine ⟨fun j hj => ?_, fun n hn β => ?_⟩
  · rw [h.cQ j hj]
    exact Finset.prod_ne_zero_iff.2 fun i _ => inv_ne_zero (mul_ne_zero (Nat.cast_ne_zero.2 (idx_ne_zero _ _ (by omega)))
      (Nat.cast_ne_zero.2 (idx_ne_zero _ _ (by omega))))
  · rw [h.εT n hn β, Finsupp.single_ne_zero]
    refine Finset.prod_ne_zero_iff.2 fun i _ => ?_
    generalize F.eqv n β i = u
    obtain rfl : n = (F.Q i).s + 1 + 1 := hn.trans (F.Q i).hs.symm
    exact (wt_ne_zero _).2 u
end GlobalTheory.QPl.PinTest
