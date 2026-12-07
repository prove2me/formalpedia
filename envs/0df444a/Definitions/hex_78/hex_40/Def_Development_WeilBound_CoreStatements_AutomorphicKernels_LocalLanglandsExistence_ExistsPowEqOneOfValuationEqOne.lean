-- Prove2me | Definitions.hex_78.hex_40.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_LocalLanglandsExistence_ExistsPowEqOneOfValuationEqOne
-- name    : Development_WeilBound_CoreStatements_AutomorphicKernels_LocalLanglandsExistence_ExistsPowEqOneOfValuationEqOne
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T08:01:59.30648+00:00
-- url     : https://prove2.me/theorems/78402716-3a53-58bd-8398-ddd55967aa0f
-- title:
--   Exists Pow Eq One Of Valuation Eq One
-- statement:
--   Definitions and structural lemmas for Exists Pow Eq One Of Valuation Eq One, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/LocalLanglandsExistence/ExistsPowEqOneOfValuationEqOne.lean

import Definitions.hex_20.hex_17.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_LocalLanglandsExistence_KernelCond
import Definitions.hex_43.hex_a5.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_LocalLanglandsExistence_KernelCondGlob
import Definitions.hex_0c.hex_80.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_LocalLanglandsExistence_HasExponentMulOfIsUnram
import Definitions.hex_c5.hex_3b.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_LocalLanglandsExistence_LaurentMonomialEqOneOfCircle
import Definitions.hex_53.hex_4f.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_LocalLanglandsExistence_KernelCondTwCircleOfRootsOfUnity
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain ValuativeRel Formalism.ConjugateSelfDual ReciprocityTheory.Gal
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL GlobalTheory.WeilDeligne GlobalTheory.LocLanglands
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
namespace PositivityTheory.Pf1.LocalLanglands.HeckeKernelConditions
namespace RootOfUnityValuation
section Roots
def IsRoot (z : ℂˣ) : Prop := ∃ n : ℕ, 0 < n ∧ z ^ n = 1
def IsCls (d : ℤ) (a : ℂˣ) (μ : ℂ) : Prop := ∃ q : ℕ, 0 < q ∧ μ ^ q = ((a ^ ((q : ℤ) * d) : ℂˣ) : ℂ)
end Roots
section Eig
open GlobalTheory.WeilRestrict Polynomial
variable {Ω : Type} [Field Ω] {A : ValuationSubring Ω}
  {K L : Type} [Field K] [NumberField K] [Algebra K Ω] [IsAlgClosure K Ω]
  [Field L] [NumberField L] [Algebra L Ω] [IsAlgClosure L Ω] [Algebra K L] [IsScalarTower K L Ω]
  {v : HeightOneSpectrum (𝓞 K)} {v' : HeightOneSpectrum (𝓞 L)}
end Eig
section Partial
open Polynomial
variable {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω]
  {A : ValuationSubring Ω} {w : HeightOneSpectrum (𝓞 E)} {h : IsPlaceOver A w}
end Partial
section Decomp
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
end Decomp
section Main
open GlobalTheory.WeilRestrict
variable {Ω : Type} [Field Ω] {A : ValuationSubring Ω}
end Main
end RootOfUnityValuation
section Top
open RootOfUnityValuation GlobalTheory.WeilRestrict
variable {Ω : Type} [Field Ω] {A : ValuationSubring Ω}
end Top
end PositivityTheory.Pf1.LocalLanglands.HeckeKernelConditions
end


