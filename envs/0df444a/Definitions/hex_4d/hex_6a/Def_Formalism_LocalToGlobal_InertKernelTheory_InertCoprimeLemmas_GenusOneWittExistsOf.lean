-- Prove2me | Definitions.hex_4d.hex_6a.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_GenusOneWittExistsOf
-- name    : Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_GenusOneWittExistsOf
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-03T15:22:17.410747+00:00
-- url     : https://prove2.me/theorems/4d6a1f67-93b4-50ef-8514-34d68e547cf6
-- title:
--   Genus One Witt Exists Of
-- statement:
--   Definitions and structural lemmas for Genus One Witt Exists Of, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/GenusOneWittExistsOf.lean

import Mathlib
import Definitions.hex_d6.hex_2d.Def_Formalism_LocalToGlobal_InertKernelTheory_StatementModel
import Definitions.hex_6c.hex_14.Def_Formalism_LocalToGlobal_InertKernelTheory_GenusOneModelExistsLattice
import Definitions.hex_6d.hex_8b.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_FormalExponentialAgree
import Definitions.hex_b1.hex_41.Def_Formalism_LocalToGlobal_TorsionIntegrality_WeierstrassTwoTorsion_FlowTwoTorsionWp
import Definitions.hex_b1.hex_05.Def_Formalism_LocalToGlobal_TorsionIntegrality_SecondCoefficientNorms_BinomialSeriesCoefficients_Points
import Definitions.hex_2a.hex_6e.Def_Formalism_LocalToGlobal_TorsionIntegrality_SecondCoefficientNorms_CurveEndoAll
import Definitions.hex_4a.hex_4b.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_AdditionIdentityOfSigmaFormulaUnit
import Definitions.hex_12.hex_bf.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_FormalGroupLawFirstHalfHolds
import Definitions.hex_b3.hex_26.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_FormalGroupCommon_ExpLog
import Definitions.hex_18.hex_b7.Def_Formalism_ThetaLogCoordinates_UniformThetaSubstitution_FinalS
import Theorems.hex_75.hex_55.Thm_Formalism_L2_Th1_B_Ph_hs

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PowerSeries
noncomputable section
namespace Formalism.L2.KerInert.MC
section Alg
variable {A : Type*} [CommRing A] (a1 a2 a3 a4 a6 U Ui r s t u w v : A)
end Alg
open Formalism.L2.Th1.A
section Ring
variable {R : Type} [CommRing R] (W : WeierstrassCurve R) (C : WeierstrassCurve.VariableChange R)
def den : R⟦X⟧ := 1 + PowerSeries.C C.s * X + PowerSeries.C (C.t - C.s * C.r) * wSer W
def vv : R⟦X⟧ := invOfUnit (den W C) 1
def phi : R⟦X⟧ := PowerSeries.C (C.u : R) * (X - PowerSeries.C C.r * wSer W) * vv W C
def psi : R⟦X⟧ := PowerSeries.C ((C.u : R) ^ 3) * wSer W * vv W C
end Ring
section Subst
variable {R : Type} [CommRing R]
end Subst
section Field
variable {K : Type} [Field K] [CharZero K] (W : WeierstrassCurve K) (C : WeierstrassCurve.VariableChange K)
end Field
section Integral
open Formalism.L2.Th1.C
variable {K : Type} [Field K] [CharZero K] (R' : Subring K)
variable {R'}
end Integral
end Formalism.L2.KerInert.MC
namespace Formalism.L2.KerInert.ModelP
open NumberField Formalism.BasicNotions Formalism.MainNotions.GL3Theta Formalism.MainNotions.TaylorLogMetric
section Norms
variable {p : ℕ} [Fact p.Prime]
abbrev RB (p : ℕ) [Fact p.Prime] : Subring ℂ_[p] := Formalism.G.unitBall ℂ_[p]
end Norms
section G
variable {p : ℕ} [Fact p.Prime]
end G
section EndInt
variable {p : ℕ} [Fact p.Prime]
end EndInt
end Formalism.L2.KerInert.ModelP
namespace Formalism.L2.KerInert.ModelP
open NumberField Formalism.BasicNotions Formalism.MainNotions.GL3Theta Formalism.MainNotions.TaylorLogMetric Formalism.L2.Th1.A
section Ph
variable {p : ℕ} [Fact p.Prime]
abbrev Fg (g : G1 p) : PowerSeries ℂ_[p] :=
  PowerSeries.subst (PowerSeries.C (((g.C.u⁻¹ : ℂ_[p]ˣ) : ℂ_[p])) * logSer g.W) (sgSer g.lam g.abelian₂)
theorem hs0 {σ : Type*} {s : MvPowerSeries σ ℂ_[p]} (hs : MvPowerSeries.constantCoeff s = 0) : HasSubst s :=
  HasSubst.of_constantCoeff_zero hs
end Ph
section Simeq
variable {p : ℕ} [Fact p.Prime]
end Simeq
section Ops
variable {p : ℕ} [Fact p.Prime]
variable {σ κ : Type} [Finite σ] (s : σ → MvPowerSeries κ ℂ_[p]) (hs : ∀ i, MvPowerSeries.constantCoeff (s i) = 0)
include hs
end Ops
section Assembly
variable {p : ℕ} [Fact p.Prime]
end Assembly
end Formalism.L2.KerInert.ModelP


