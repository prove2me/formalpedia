-- Prove2me | Definitions.hex_39.hex_5e.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_CuspidalRangeOfReproUnipotent
-- name    : Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_CuspidalRangeOfReproUnipotent
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T06:01:27.718163+00:00
-- url     : https://prove2.me/theorems/395ee1e3-e6f4-4c77-8e65-6d23399ced72
-- title:
--   Cuspidal Range Of Repro Unipotent
-- statement:
--   Definitions and structural lemmas for Cuspidal Range Of Repro Unipotent, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/UnimodularSchurMeasures/CuspidalRangeOfReproUnipotent.lean

import Definitions.hex_d5.hex_fe.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_SphericalFunctionIntegrableOfLocal
import Definitions.hex_7a.hex_0a.Def_Formalism_FlagUnipotentLattices_HalfDeltaL1Bound
import Definitions.hex_c3.hex_8b.Def_Formalism_FlagUnipotentLattices_KappaAssemblyOf
import Definitions.hex_f0.hex_b0.Def_Formalism_FlagUnipotentLattices_CuspThresholdBound
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_3c.hex_32.Thm_Formalism_NormUnitaryCountingLemmas_NU_rep
import Theorems.hex_61.hex_46.Thm_Formalism_NormUnitaryCountingLemmas_ShearCoefficients_CoeffHom_prod

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.MainNotions.LeviCoordinates
open MeasureTheory NumberField Matrix Finset
open scoped InnerProductSpace ComplexOrder ENNReal
open Formalism.MainNotions.S Formalism.MainNotions.PlaceDegreeData Formalism.MainNotions.BridgeLemma
abbrev cu_mu (X : CData) : Measure X.I.GA := X.I.muA X.μf
instance cu_sfin (X : CData) : SigmaFinite (cu_mu X) := by
  unfold cu_mu AutInst.muA
  infer_instance
def cu_cst (X : CData) (ν : Measure X.I.GA) (f : X.I.GA → ℂ) (x : X.I.GA) : ℂ := ∫ m, f (m * x) ∂ν
structure cu_NObj (X : CData) where
  μN : ∀ v : InfinitePlace X.I.F, Measure (Formalism.REAL.UJ (X.I.ε v))
  [sN : ∀ v, SigmaFinite (μN v)]
  μNf : Measure X.I.Gf
  [sNf : SigmaFinite μNf]
  lam : Measure X.I.GA
attribute [instance] cu_NObj.sN cu_NObj.sNf
namespace cu_NObj
variable {X : CData} (O : cu_NObj X)
def μNA : Measure X.I.GA := (Measure.pi O.μN).prod O.μNf
def IsOn (W : Submodule X.I.E (Fin X.I.n → X.I.E)) : Prop := O.μNA (X.I.NA W)ᶜ = 0
def IsWeil : Prop :=
  ∀ F : X.I.GA → ℂ, Integrable F (cu_mu X) → ∫ y, F y ∂(cu_mu X) = ∫ y, ∫ n, F (n * y) ∂O.μNA ∂O.lam
def CstInv (ν : Measure X.I.GA) (f : X.I.GA → ℂ) : Prop :=
  ∀ᵐ y ∂O.lam, ∃ c : ℂ, ∀ᵐ n ∂O.μNA, cu_cst X ν f (n * y) = c
def PhPZero (x : X.I.GA) : Prop :=
  ∃ v, ∀ᵐ y ∂O.lam, ∫ n, phLoc (X.I.ε v) (X.σ v) (X.w v) ((x.1 v)⁻¹ * (n * y.1 v)) ∂(O.μN v) = 0
end cu_NObj
def cu_Repro (X : CData) (ν : Measure X.I.GA) (f : X.I.GA → ℂ) : Prop :=
  ∀ᵐ x ∂(cu_mu X),
    Integrable (fun p : X.I.GA × X.I.GA => f (p.1 * x * p.2) * X.φ p.2) (ν.prod (cu_mu X)) ∧
      ∀ᵐ m ∂ν, f (m * x) = ∫ g, f (m * x * g) * X.φ g ∂(cu_mu X)
namespace cu
variable (X : CData)
def ReproStep : Prop :=
  ∀ T : X.L2 →L[ℂ] X.L2, X.IsOp T → IsStarProjection T → ∀ Fv ∈ X.rg T,
    ∀ W : Submodule X.I.E (Fin X.I.n → X.I.E), X.I.IsIsot W → ∀ ν : Measure X.I.GA, X.I.IsNQuotMeas W ν →
      cu_Repro X ν (X.I.ext Fv)
def UnipStep : Prop :=
  ∀ W : Submodule X.I.E (Fin X.I.n → X.I.E), X.I.IsIsot W → ∃ O : cu_NObj X, O.IsOn W ∧ O.IsWeil ∧
    (∀ x, O.PhPZero x) ∧
    ∀ T : X.L2 →L[ℂ] X.L2, X.IsOp T → IsStarProjection T → ∀ Fv ∈ X.rg T,
      ∀ ν : Measure X.I.GA, X.I.IsNQuotMeas W ν → O.CstInv ν (X.I.ext Fv)
end cu
def cu_wt (X : CData) (s : ℝ) (g : X.I.GA) : ℝ := Real.exp (s * ∑ v, cartanDistance (X.I.ε v) (g.1 v))
namespace cu
variable (X : CData)
def HaarGrowth : Prop :=
  ∀ s : ℝ, 0 ≤ s →
    (∀ v, 1 ≤ q0At X.I v →
      2 * (X.I.n : ℝ) * Real.sqrt (2 * (q0At X.I v : ℝ)) + s < X.h / 8 / Real.sqrt (2 * (q0At X.I v : ℝ))) →
    Integrable (fun g => ‖X.φ g‖ * cu_wt X s g) (cu_mu X)
def GrowthStep : Prop :=
  ∀ T : X.L2 →L[ℂ] X.L2, X.IsOp T → IsStarProjection T → ∀ Fv ∈ X.rg T,
    ∀ W : Submodule X.I.E (Fin X.I.n → X.I.E), X.I.IsIsot W → ∀ ν : Measure X.I.GA, X.I.IsNQuotMeas W ν →
      ∀ᵐ x ∂(cu_mu X), ∃ B : ℝ, ∀ᵐ p ∂(ν.prod (cu_mu X)), X.φ p.2 ≠ 0 →
        ‖X.I.ext Fv (p.1 * x * p.2)‖ ≤ B * cu_wt X (2 * (X.I.n : ℝ) ^ 2) p.2
def MeasStep : Prop :=
  ∀ T : X.L2 →L[ℂ] X.L2, X.IsOp T → IsStarProjection T → ∀ Fv ∈ X.rg T,
    ∀ W : Submodule X.I.E (Fin X.I.n → X.I.E), X.I.IsIsot W → ∀ ν : Measure X.I.GA, X.I.IsNQuotMeas W ν →
      ∀ᵐ x ∂(cu_mu X), AEStronglyMeasurable (fun p : X.I.GA × X.I.GA => X.I.ext Fv (p.1 * x * p.2)) (ν.prod (cu_mu X))
def PointRepro : Prop :=
  ∀ T : X.L2 →L[ℂ] X.L2, X.IsOp T → IsStarProjection T → ∀ Fv ∈ X.rg T,
    ∀ W : Submodule X.I.E (Fin X.I.n → X.I.E), X.I.IsIsot W → ∀ ν : Measure X.I.GA, X.I.IsNQuotMeas W ν →
      ∀ᵐ x ∂(cu_mu X), ∀ᵐ m ∂ν,
        X.I.ext Fv (m * x) = ∫ g, X.I.ext Fv (m * x * g) * X.φ g ∂(cu_mu X)
end cu
def cu_absS (X : CData) (x : X.I.GA) : ℝ≥0∞ := ∑' γ : X.I.GFset, ‖X.φ (x⁻¹ * (γ : X.I.GA) * x)‖ₑ
def cu_Kc (X : CData) (B : ℝ) : ℝ := (Real.exp B / (1 - Real.exp (-B))) ^ Fintype.card (InfinitePlace X.I.F)
namespace cu
variable (X : CData)
def Act (t : ℝ) : ℝ := (3 * Real.sqrt (X.I.n : ℝ) / t ^ 2) ^ (2 * X.I.n ^ 2 * X.I.f)
def SizeStep : Prop :=
  ∃ τ : X.I.GA → ℝ, (∀ y, 0 < τ y) ∧ (∀ γ ∈ X.I.GFset, ∀ y, τ (γ * y) = τ y) ∧
    (∀ y, X.FarCount (Act X (τ y)) (2 * (X.I.n : ℝ) ^ 2) {y}) ∧
    (∀ y g, X.φ g ≠ 0 → τ y * Real.exp (-(1 / (X.I.f : ℝ)) * ∑ v, cartanDistance (X.I.ε v) (g.1 v)) ≤ τ (y * g)) ∧
    ∀ W : Submodule X.I.E (Fin X.I.n → X.I.E), X.I.IsIsot W → ∀ x, ∃ c : ℝ, 0 < c ∧ ∀ m ∈ X.I.NA W, c ≤ τ (m * x)
def NullStep : Prop :=
  ∀ Z : Set X.I.GA, X.μ Z = 0 → ∀ ν : Measure X.I.GA, IsFiniteMeasure ν →
    ∀ᵐ x ∂(cu_mu X), ∀ᵐ p ∂(ν.prod (cu_mu X)), X.I.rep X.fund (p.1 * x * p.2) ∉ Z
def FinStep : Prop :=
  ∀ T : X.L2 →L[ℂ] X.L2, X.IsOp T → IsStarProjection T → FiniteDimensional ℂ (X.rg T)
end cu
namespace cu
variable (X : CData)
def MeasMul : Prop := Measurable fun p : X.I.GA × X.I.GA => p.1 * p.2
def CountGF : Prop := (X.I.GFset).Countable
def ExtMeas : Prop :=
  ∀ T : X.L2 →L[ℂ] X.L2, X.IsOp T → IsStarProjection T → ∀ Fv ∈ X.rg T, AEStronglyMeasurable (X.I.ext Fv) (cu_mu X)
def ReproAE : Prop :=
  ∀ T : X.L2 →L[ℂ] X.L2, X.IsOp T → IsStarProjection T → ∀ Fv ∈ X.rg T,
    ∀ᵐ z ∂(cu_mu X), X.I.ext Fv z = ∫ g, X.I.ext Fv (z * g) * X.φ g ∂(cu_mu X)
end cu
section Gen
variable {G : Type*} [Group G] [MeasurableSpace G] [MeasurableMul G] (μ : Measure G) [SFinite μ] [μ.IsMulLeftInvariant]
end Gen
namespace cu_NObj
variable {X : CData} (O : cu_NObj X)
def IsWeilNull : Prop :=
  ∀ Z : Set X.I.GA, cu_mu X Z = 0 → ∀ᵐ y ∂O.lam, ∀ᵐ n ∂O.μNA, n * y ∉ Z
def RInv (v : InfinitePlace X.I.F) : Prop :=
  ∀ᵐ n₀ ∂(O.μN v), ∀ F : Formalism.REAL.UJ (X.I.ε v) → ℂ, ∫ n, F (n * n₀) ∂(O.μN v) = ∫ n, F n ∂(O.μN v)
def LocZero (v : InfinitePlace X.I.F) : Prop :=
  ∀ a : Formalism.REAL.UJ (X.I.ε v), ∀ᵐ b ∂(Formalism.REAL.muG (X.I.ε v)),
    ∫ n, phLoc (X.I.ε v) (X.σ v) (X.w v) (a⁻¹ * (n * b)) ∂(O.μN v) = 0
end cu_NObj
namespace cu
variable (X : CData)
def ExtInv : Prop :=
  ∀ T : X.L2 →L[ℂ] X.L2, X.IsOp T → IsStarProjection T → ∀ Fv ∈ X.rg T,
    ∃ f' : X.I.GA → ℂ, (∀ γ ∈ X.I.GFset, ∀ y, f' (γ * y) = f' y) ∧ X.I.ext Fv =ᵐ[cu_mu X] f'
def UnipFine : Prop :=
  ∀ W : Submodule X.I.E (Fin X.I.n → X.I.E), X.I.IsIsot W → ∃ O : cu_NObj X, O.IsOn W ∧ O.IsWeil ∧ O.IsWeilNull ∧
    O.μNA ≠ 0 ∧ ∃ v, O.RInv v ∧ O.LocZero v
end cu
namespace cu
def Fine (X : CData) : Prop :=
  UnipFine X ∧ HaarGrowth X ∧ SizeStep X ∧ X.KernelDiag ∧ ReproAE X ∧ ExtInv X ∧ ExtMeas X ∧ MeasMul X ∧ CountGF X
end cu
def cu_StepsCusp (n₀ : ℕ) (A C : ℝ) : Prop :=
  ∀ X : CData, X.HypB n₀ A → X.GapAboveThreeHalvesPower → X.GapAboveSquareRootThreshold C → cu.Fine X
end Formalism.MainNotions.LeviCoordinates


