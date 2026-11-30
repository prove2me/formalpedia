-- Prove2me | Definitions.hex_6d.hex_8b.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_FormalExponentialAgree
-- name    : Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_FormalExponentialAgree
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T06:59:42.060217+00:00
-- url     : https://prove2.me/theorems/6d8bc423-046b-504c-9e19-161bea14e2a1
-- title:
--   Formal Exponential Agree
-- statement:
--   Definitions and structural lemmas for Formal Exponential Agree, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/FormalExponentialAgree.lean

import Definitions.hex_0a.hex_2f.Def_Formalism_SharpRestriction_GlobalSchurBounds_GL3Theta
import Definitions.hex_6d.hex_77.Def_Formalism_LocalToGlobal_TorsionIntegrality_FrobeniusFibreCurves_StatementW
import Definitions.hex_4f.hex_bd.Def_Formalism_LocalToGlobal_TorsionIntegrality_CMGoodModels_Statement
import Definitions.hex_28.hex_74.Def_Formalism_ThetaLogCoordinates_UniformThetaSubstitution_CyclicPowerClassOfExpEquiv
import Definitions.hex_b1.hex_41.Def_Formalism_LocalToGlobal_TorsionIntegrality_WeierstrassTwoTorsion_FlowTwoTorsionWp
import Definitions.hex_03.hex_62.Def_Formalism_LocalToGlobal_TorsionIntegrality_WeierstrassTwoTorsion_TwoTorsionU
import Definitions.hex_0d.hex_4c.Def_Formalism_LocalToGlobal_TorsionIntegrality_FrobeniusFibreCurves_LogarithmicSubstitution_ConstantCoeffSeriesAtVariable
import Definitions.hex_a7.hex_73.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_PowerSeriesNormUnits_NormUnitsSubstitution
import Definitions.hex_b3.hex_26.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_FormalGroupCommon_ExpLog
import Definitions.hex_10.hex_d8.Def_Formalism_LocalToGlobal_TorsionIntegrality_FrobeniusFibreCurves_LogarithmicSubstitution_OneAddMulDerivLogSubst
import Definitions.hex_70.hex_c2.Def_Formalism_LocalToGlobal_TorsionIntegrality_FrobeniusFibreCurves_FinalC
import Theorems.hex_48.hex_f9.Thm_Formalism_ELL_FormalGroupPointsParam_Ev_add
import Theorems.hex_0c.hex_c1.Thm_Formalism_FG_InjVAux_HasOrd_add
import Theorems.hex_e6.hex_18.Thm_Formalism_FG_InvIntVAux_Low_add

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.L2.KerInert.Dict
open Formalism.BasicNotions Formalism.MainNotions.GL3Theta Formalism.MainNotions.TaylorLogMetric NumberField
def SimeqAgree : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (σ : Type) (f g : MvPowerSeries σ ℂ_[p]),
    Formalism.MainNotions.GL3Theta.Simeq f g ↔ Formalism.InvariantFactorPaths.G7.Simeq f g
def LogAgree : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (W : WeierstrassCurve ℂ_[p]) (wq : PowerSeries ℂ_[p]), IsWq W wq →
    flog W wq = Formalism.L2.Th1.A.logSer W
def ExAgree : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (g : G1 p), g.Ok → g.ex = Formalism.L2.Th1.A.expSer g.W
def AddAgree : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (g : G1 p), g.Ok → ∀ (σ : Type) (a b : MvPowerSeries σ ℂ_[p]),
    MvPowerSeries.constantCoeff a = 0 → MvPowerSeries.constantCoeff b = 0 →
    g.add a b = MvPowerSeries.subst ![a, b] (Formalism.L2.Th1.A.fgl g.W)
def PhAgree : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (g : G1 p) (s2 : ℂ_[p]), g.Ok →
    PowerSeries.rescale (((g.C.u⁻¹ : ℂ_[p]ˣ) : ℂ_[p])) (sgSer g.lam g.abelian₂) =
      PowerSeries.C (((g.C.u⁻¹ : ℂ_[p]ˣ) : ℂ_[p])) * Formalism.L2.Th1.B.sgW g.W s2 →
    g.ph = Formalism.L2.Th1.B.phW g.W s2
def SigmaCurveInert : Prop :=
  ∀ (D : D7) (p : ℕ) [Fact p.Prime] (cc : Ideal (𝓞 D.host.K)) (δ : ℂ) (g : G1 p), At D cc δ g →
    5 ≤ p → InertK D p → ModelOverW g.lam g.abelian₂ g.C →
    ∃ s2 : ℂ_[p], s2 ∈ Formalism.L2.Th1.CM.MaximalUnramifiedExtension p ∧
      PowerSeries.rescale (((g.C.u⁻¹ : ℂ_[p]ˣ) : ℂ_[p])) (sgSer g.lam g.abelian₂) =
        PowerSeries.C (((g.C.u⁻¹ : ℂ_[p]ˣ) : ℂ_[p])) * Formalism.L2.Th1.B.sgW g.W s2
open PowerSeries
section
variable {p : ℕ} [Fact p.Prime]
end
end Formalism.L2.KerInert.Dict


