-- Prove2me | Definitions.hex_da.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstantCoeffDpolyNEqDerivAt0
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstantCoeffDpolyNEqDerivAt0
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-29T05:10:45.153559+00:00
-- url     : https://prove2.me/theorems/da0e4bc6-fa8b-526b-9781-a280b0bb1c08
-- title:
--   Constant Coeff Dpoly NEq Deriv At0
-- statement:
--   Definitions and structural lemmas for Constant Coeff Dpoly NEq Deriv At0, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConstantCoeffDpolyNEqDerivAt0.lean

import Mathlib
import Definitions.hex_90.hex_87.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NonemptyValExtOfOverLa
import Definitions.hex_ab.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIntegralInvariantDerivationLog
import Definitions.hex_3d.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DerivAt0EqSumOfSubset
import Definitions.hex_ba.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsExpEqOfSubstLg
import Definitions.hex_56.hex_12.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ConstantCoeffInvariantOperatorAlongMatrix
import Definitions.hex_2f.hex_54.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_WickVanishing_LogChain
import Theorems.hex_9c.hex_16.Thm_GlobalTheory_FormalCalc_pderiv_subst
import Theorems.hex_eb.hex_96.Thm_GlobalTheory_FormalLog_pderiv_subst
import Theorems.hex_52.hex_dd.Thm_ReciprocityTheory_ChartRestriction_G_TB_LogPf_pderiv_subst

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.ExpCoord
open MvPowerSeries ReciprocityTheory.PGsh GlobalTheory.FGDepth ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ Formalism.L2.Pj GlobalTheory.LawLog
open ReciprocityTheory.ChartRestriction.G.TB.LogPf (pderiv_subst)
section Deriv
variable {C : Type} [Field C] {σ : Type}
variable [CharZero C] (v : AddValuation C (WithTop ℝ))
include v
end Deriv
section Chain
variable {C : Type} [Field C] [CharZero C] {v : AddValuation C (WithTop ℝ)} {d : ℕ}
variable (L : LogFGL v d) {n : ℕ} {Λ : Type} [Fintype Λ] (β : Λ → Fin n → C) (w : Λ → Fin d → C)
def lin (j : Fin n) : Fin d → MvPowerSeries Λ C :=
  fun e => ∑ l, (β l j * w l e) • (X l : MvPowerSeries Λ C)
def psi : Fin n × Fin d → MvPowerSeries Λ C :=
  fun q => subst (lin β w q.1) (expOf L q.2)
end Chain
end GlobalTheory.ExpCoord


