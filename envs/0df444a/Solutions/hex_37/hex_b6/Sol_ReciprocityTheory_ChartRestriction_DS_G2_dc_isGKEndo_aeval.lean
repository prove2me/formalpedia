-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.G2.dc_isGKEndo_aeval
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-30T16:55:27.465037+00:00
-- url     : https://prove2.me/submissions/251d82d7-56db-4a68-ab0f-0f23d408d20b

import Definitions.hex_b2.hex_1e.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_ExceptionalGroupG2_TensorProductsG2_Unitarize
import Definitions.hex_76.hex_c1.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_BochnerInequality_CasimirGapAtNoncompactWeight
import Definitions.hex_4b.hex_9e.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_ExceptionalGroupG2_BochnerG2_CasimirGapAtNoncompactWeight
import Definitions.hex_a6.hex_81.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_AnalyticVectors_Unitary
import Definitions.hex_7c.hex_d6.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_DecompA
import Definitions.hex_8b.hex_25.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_ExceptionalGroupG2_StdGap
import Definitions.hex_c5.hex_03.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_ExceptionalGroupG2_ExistenceG2_AnyDec
import Definitions.hex_9f.hex_ff.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_ExceptionalGroupG2_ExistenceG2_DataGenSubIrred
import Definitions.hex_5c.hex_86.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_ExceptionalGroupG2_ExistenceG2_HasGelfandCharSigLam
import Definitions.hex_59.hex_e0.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_ExceptionalGroupG2_TensorProductsG2_DecompB
import Theorems.hex_72.hex_c3.Thm_P2M_ReciprocityTheory_ChartRestriction_DS_G2_dc_isGKEndo_add__e4e8c38bca8c
import Theorems.hex_c2.hex_a5.Thm_P2M_ReciprocityTheory_ChartRestriction_DS_G2_dc_isGKEndo_smul__cecb5dae089f
import Theorems.hex_e5.hex_72.Thm_P2M_ReciprocityTheory_ChartRestriction_DS_G2_dc_isGKEndo_mul__e68e871e7fcc
import Theorems.hex_d8.hex_d8.Thm_P2M_ReciprocityTheory_ChartRestriction_DS_G2_dc_isGKEndo_one__d8891ae1689a
import Theorems.hex_17.hex_7b.Thm_Formalism_MainNotions_S_LevR_Ctx_IsEePM_zero
import Theorems.hex_6e.hex_49.Thm_PI_UnitaryGroupMassFormula_PolyCoef_IsPD_add
import Theorems.hex_1b.hex_02.Thm_PI_UnitaryGroupMassFormula_PolyCoef_Sep_add
import Theorems.hex_4a.hex_b3.Thm_ReciprocityTheory_ChartRestriction_DS_AdmA_add
import Theorems.hex_0b.hex_db.Thm_ReciprocityTheory_ChartRestriction_DS_AdmA_zero
import Theorems.hex_2c.hex_79.Thm_ReciprocityTheory_ChartRestriction_DS_IsSmoothVecU_add


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Polynomial Finset
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.G2
variable {n : ℕ}
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {D : Submodule ℂ H}
  {ε : Fin n → Bool} {σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)} {E : Fin n → Fin n → Module.End ℂ D}
  {S : Submodule ℂ D} {dual : Bool}
namespace ReciprocityTheory.ChartRestriction.DS.G2
theorem _root_.solution {A : Module.End ℂ (Fin n → D)} (hA : IsGKEndo dual ε σ E S A) (p : ℂ[X]) :
    IsGKEndo dual ε σ E S (aeval A p) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add]; exact dc_isGKEndo_add' hp hq
  | monomial k a =>
    rw [aeval_monomial, Module.algebraMap_end_eq_smul_id]
    refine dc_isGKEndo_mul' (dc_isGKEndo_smul' dc_isGKEndo_one' a) ?_
    induction k with
    | zero => rw [pow_zero]; exact dc_isGKEndo_one'
    | succ k ih => rw [pow_succ]; exact dc_isGKEndo_mul' ih hA
end ReciprocityTheory.ChartRestriction.DS.G2
