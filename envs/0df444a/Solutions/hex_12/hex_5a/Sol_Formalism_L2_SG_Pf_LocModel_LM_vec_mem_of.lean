-- Prove2me | solution 1 for Formalism.L2.SG.Pf.LocModel.LM.vec_mem_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T20:06:13.555514+00:00
-- url     : https://prove2.me/submissions/76adf810-0043-486b-ba21-38a3ca391e61

import Mathlib
import Definitions.hex_b1.hex_2e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DataCut
import Definitions.hex_53.hex_b3.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_SupportProposition
import Definitions.hex_e5.hex_46.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_DataInst
import Definitions.hex_f8.hex_27.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_LocalModelsSplitCofinite
import Definitions.hex_d2.hex_e1.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ProductFormulaHaar_BasisEApply
import Definitions.hex_6f.hex_e8.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ProductFormulaHaar_DenEqOneOfForallPadicNormLeOne
import Definitions.hex_d0.hex_4a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LocalOrbitGerms
import Definitions.hex_5f.hex_47.Def_Formalism_DoubleCosetMeasures_LatticeCoset
import Definitions.hex_69.hex_43.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LocModel
import Theorems.hex_3b.hex_81.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_Bd_mul_mem
import Theorems.hex_40.hex_31.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_Sm_mul_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.LocModel Formalism.L2.SG.Pf.LocModel.LM
open NumberField Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.CntLocal IsDedekindDomain
open Classical ValuativeRel
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace Formalism.L2.SG.Pf.LocModel.LM
theorem _root_.solution {K : Type} [Field K] (R : Subring K) {ι : Type} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι K) (hM : ∀ i j, M i j ∈ R) (hd : M.det ≠ 0) (hdi : (M.det)⁻¹ ∈ R) (c : ι → K)
    (hc : ∀ j, Matrix.vecMul c M j ∈ R) : ∀ i, c i ∈ R := by
  intro i
  have hinv : M * M⁻¹ = 1 := Matrix.mul_nonsing_inv M (isUnit_iff_ne_zero.mpr hd)
  have hcv : c = Matrix.vecMul (Matrix.vecMul c M) M⁻¹ := by
    rw [Matrix.vecMul_vecMul, hinv, Matrix.vecMul_one]
  let M' : Matrix ι ι R := fun a b => ⟨M a b, hM a b⟩
  have hadj : ∀ a b, M.adjugate a b ∈ R := by
    intro a b
    have e : M = R.subtype.mapMatrix M' := by ext a b; rfl
    rw [e, ← RingHom.map_adjugate]
    exact (M'.adjugate a b).2
  have hinvR : ∀ a b, M⁻¹ a b ∈ R := by
    intro a b
    rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv]
    exact R.mul_mem hdi (hadj a b)
  rw [hcv]
  exact R.sum_mem fun j _ => R.mul_mem (hc j) (hinvR j i)
end Formalism.L2.SG.Pf.LocModel.LM
