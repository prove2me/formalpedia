-- Prove2me | solution 1 for PI.Dv.Tr.finrank_range_eps_mul_eS_eq_nS_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T03:44:53.39657+00:00
-- url     : https://prove2.me/submissions/4659425a-d34b-4e8d-9ad2-cf1006afd0c2

import Mathlib
import Definitions.hex_8f.hex_89.Def_Formalism_PeriodIntegrals_DivisionRowsRationalLattice
import Definitions.hex_46.hex_cb.Def_Formalism_HarderNarasimhan_FinalCor
import Definitions.hex_e8.hex_f3.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IdempotentTransfer_TraceFormulaOfRankDegree
import Definitions.hex_ba.hex_1a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IdempotentTransfer_ESMulESOfNeZero
import Definitions.hex_be.hex_5a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IdempotentTransfer_CharacteristicPolynomialCompatibility
import Definitions.hex_f7.hex_b2.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IdempotentTransfer_NormAtAddLe
import Definitions.hex_b4.hex_97.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IdempotentTransfer_DegGeOfInj
import Definitions.hex_85.hex_14.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IdempotentTransfer_FgOfLeL
import Definitions.hex_4e.hex_c3.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IdempotentTransfer_DegTop
import Definitions.hex_e6.hex_2c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IdempotentTransfer_TraceFiniteOrder
import Definitions.hex_25.hex_a9.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IdempotentTransfer_RankIdentity
import Theorems.hex_aa.hex_87.Thm_PI_Dv_Tr_eS_comm
import Theorems.hex_49.hex_a8.Thm_PI_Dv_Tr_eS_idem
import Theorems.hex_e4.hex_2c.Thm_PI_Dv_Tr_eps_idem
import Theorems.hex_b5.hex_40.Thm_PI_Dv_Tr_finrank_range_idem
import Theorems.hex_f5.hex_29.Thm_PI_Dv_Tr_mul_idem
import Theorems.hex_92.hex_98.Thm_PI_Dv_Tr_trace_mul_eS


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.Dv PI.Dv.Tr
open PI.Dv Module NumberField
variable {K : Type} [Field K] [CharZero K] {G : Type} [Group G] [Fintype G]
namespace PI.Dv.Tr
theorem _root_.solution (T : GoodSet K G) (P0 P : Pair K G) (hM : M1 T P0)
    {V : Type} [AddCommGroup V] [Module K V] [FiniteDimensional K V] (ρ : Representation K G V) (s : T.S) :
    finrank K (LinearMap.range (ρ.asAlgebraHom (eps P * eS T s))) =
      nS T P s * finrank K (LinearMap.range (ρ.asAlgebraHom (eps P0 * eS T s))) := by
  obtain ⟨c, hc⟩ := trace_mul_eS T s ρ
  have hn : ∀ (Q : Pair K G), ((nS T Q s : ℕ) : K) = LinearMap.trace K (T.W s) ((T.tau s).asAlgebraHom (eps Q)) := by
    intro Q
    rw [nS]
    exact finrank_range_idem _ (by rw [← map_mul, eps_idem])
  have hidS : ∀ (Q : Pair K G), (eps Q * eS T s) * (eps Q * eS T s) = eps Q * eS T s :=
    fun Q => mul_idem (eps_idem Q) (eS_idem T s) (eS_comm T s (eps Q)).symm
  apply Nat.cast_injective (R := K)
  rw [finrank_range_idem _ (by rw [← map_mul, hidS]), Nat.cast_mul,
    finrank_range_idem _ (by rw [← map_mul, hidS]), hc, hc, ← hn, ← hn, hM s, Nat.cast_one, mul_one, mul_comm]
end PI.Dv.Tr
