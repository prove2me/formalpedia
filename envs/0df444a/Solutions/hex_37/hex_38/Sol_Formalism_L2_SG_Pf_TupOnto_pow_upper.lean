-- Prove2me | solution 1 for Formalism.L2.SG.Pf.TupOnto.pow_upper
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T13:55:26.187026+00:00
-- url     : https://prove2.me/submissions/ef462f7b-6745-49d8-8d32-d966a4cb0a77

import Mathlib
import Definitions.hex_57.hex_b0.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_TupLift
import Definitions.hex_c9.hex_09.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_TraceIntegralEstimates_LatSpanLeSpan
import Definitions.hex_de.hex_21.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IdentityCellTrace_TraceOneHolds
import Definitions.hex_32.hex_9d.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_TupOnto
import Theorems.hex_b3.hex_f3.Thm_Formalism_MainNotions_LeviCoordinates_BData_subst
import Theorems.hex_75.hex_50.Thm_Formalism_MainNotions_LowestKTypeMultiplicity_InLieN_zero
import Theorems.hex_17.hex_7b.Thm_Formalism_MainNotions_S_LevR_Ctx_IsEePM_zero
import Theorems.hex_8d.hex_d0.Thm_Formalism_NormUnitaryCountingLemmas_ShearCoefficients_CoeffHom_zero
import Theorems.hex_f4.hex_2f.Thm_UpperTheory_MU_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.TupOnto
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.TermDef
  PI.TermsAtPtFiniteW.HeisW PI.TermsAtPtFiniteW.LeviW
variable {E : Type} [Field E] [NumberField E] {n : ℕ}
  (aa : Fin n → FractionalIdeal (nonZeroDivisors (𝓞 E)) E)
namespace Formalism.L2.SG.Pf.TupOnto
theorem _root_.solution {N : Matrix (Fin n) (Fin n) E} (hN : ∀ c b, b ≤ c → N c b = 0) :
    ∀ k (c b : Fin n), (b : ℕ) < c + k → (N ^ k) c b = 0 := by
  intro k
  induction k with
  | zero =>
    intro c b h
    rw [pow_zero, Matrix.one_apply_ne]
    intro hcb
    subst hcb
    omega
  | succ k ih =>
    intro c b h
    rw [pow_succ, Matrix.mul_apply]
    refine Finset.sum_eq_zero fun d _ => ?_
    by_cases hbd : b ≤ d
    · rw [hN d b hbd, mul_zero]
    · have hdb : (d : ℕ) < b := Fin.lt_iff_val_lt_val.1 (not_le.1 hbd)
      rw [ih c d (by omega), zero_mul]
end Formalism.L2.SG.Pf.TupOnto
