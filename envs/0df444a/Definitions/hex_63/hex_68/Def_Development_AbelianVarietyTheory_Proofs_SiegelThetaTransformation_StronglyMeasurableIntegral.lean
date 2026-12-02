-- Prove2me | Definitions.hex_63.hex_68.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_StronglyMeasurableIntegral
-- name    : Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_StronglyMeasurableIntegral
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-02T18:05:42.347623+00:00
-- url     : https://prove2.me/theorems/63687929-93f4-51bc-a6bb-af6169cc43d9
-- title:
--   Strongly Measurable Integral
-- statement:
--   Definitions and structural lemmas for Strongly Measurable Integral, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SiegelThetaTransformation/StronglyMeasurableIntegral.lean

import Mathlib
import Definitions.hex_bf.hex_b5.Def_Development_AbelianVarietyTheory_Statements_HaarFundamentalDomain_KernelSt
import Definitions.hex_60.hex_64.Def_Development_AbelianVarietyTheory_BlockTheory_ClassSums_StabilizerKernelSums
import Definitions.hex_f5.hex_70.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ThetaKernelOrthonormalFrameInDomainPeriodLinear
import Definitions.hex_f4.hex_02.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ThetaFunctionSpaceHeisenbergLaws
import Definitions.hex_59.hex_54.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_RationalUnitaryGroupStructure
import Definitions.hex_23.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_AdelicUnitaryTopCong
import Definitions.hex_eb.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_FockPolynomialVectorLaws
import Definitions.hex_94.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ThetaFunctionFundamentalDomainInnerProductBasic
import Definitions.hex_50.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_WeakWeilRepCarriesDerivativesVacuaFockVectors
import Definitions.hex_71.hex_78.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_FiniteAdelicLatticeTransportLaws
import Definitions.hex_c5.hex_85.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_RowsCongrOfTrivialAtLevel
import Definitions.hex_c0.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_WeilActionFixesLevelVectorUpToUnit
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.L2.Pj MeasureTheory IsDedekindDomain NumberField Matrix Complex
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr GlobalTheory.Ker
open GlobalTheory.SW hiding Level
open GlobalTheory.IndefiniteRowSideFullHecke.StabilizerKernelSums
open scoped TensorProduct ComplexConjugate Real Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.Ker.KernelCompare
variable {D : D7} {S T : HSp D}
def CoefIntegrable : Prop := InWeilActionSetting fun _ om _ μ 𝓕 _ u => MatrixCoefficientIntegrability om μ 𝓕 u
def CoefMass : Prop := InWeilActionSetting fun C om Lv μ 𝓕 _ u => MassOff om μ 𝓕 u (C.under Lv) C.X.Λ
def WeightOff : Prop :=
  InWeilActionSetting fun {D _ T} C om Lv μ 𝓕 _ u => ∃ (θ₀ : ℝ) (b : Lt D.host.E T.rank → ℝ), θ₀ < 1 ∧ (∀ L, 0 ≤ b L) ∧
    Summable (fun L : {L // L ≠ C.X.Λ} => b L.1) ∧ ∑' L : {L // L ≠ C.X.Λ}, b L.1 ≤ θ₀ ∧
    ∀ g ∈ offGrp T (C.under Lv), ∀ L : Lt D.host.E T.rank, L.FG → IsMov (fmt T g) C.X.Λ L →
      ‖coef om μ 𝓕 u g‖ ≤ b L * ‖coef om μ 𝓕 u 1‖
def CoefLowerMass : Prop :=
  InWeilActionSetting fun {_ _ T} C om Lv μ 𝓕 _ u => coef om μ 𝓕 u 1 ≠ 0 → ∀ ν : Measure (offGrp T (C.under Lv)),
    ν.IsHaarMeasure → ν (offStab T (C.under Lv) C.X.Λ) = 1 →
      ∫⁻ g in (offStab T (C.under Lv) C.X.Λ)ᶜ, ‖‖coef om μ 𝓕 u g / coef om μ 𝓕 u 1‖‖ₑ ∂ν < 1
def CoefCont : Prop :=
  InWeilActionSetting fun {_ _ T} C om Lv μ 𝓕 _ u => Continuous fun g : offGrp T (C.under Lv) => ‖coef om μ 𝓕 u g‖
def LevelEigen : Prop :=
  ∀ (D : D7) (S T : HSp D) (C : Ctx S T), ∀ om : GA D S × GA D T →* Module.End ℂ (WO S T → ℂ), IsWeak C.ψ S T om → ∀ (Lv : SW.Level C.X) (hn : T.rank ≤ S.rank) (M : ℕ), IdemTwo Lv.w → 0 < M → (M : 𝓞 D.host.E) ∈ Lv.𝔪 → ∀ B, C.IsB B → ∀ f', C.IsBase Lv B f' → ∀ k ∈ GfC S, CongK S (stdL D.host.E S.rank) M k → ∀ (k' : GA D T) (κ : Lv.J), C.LevK Lv k' κ → ∃ c : ℂ, ‖c‖ = 1 ∧ om (k, k') (C.uVec Lv hn f') = c • C.uVec Lv hn f'
def CoefInv : Prop :=
  InWeilActionSetting fun {_ _ T} C om Lv μ 𝓕 _ u => ∀ g : offGrp T (C.under Lv), ∀ k ∈ offStab T (C.under Lv) C.X.Λ,
    ‖coef om μ 𝓕 u (g * k : offGrp T (C.under Lv))‖ = ‖coef om μ 𝓕 u g‖
end GlobalTheory.Ker.KernelCompare


