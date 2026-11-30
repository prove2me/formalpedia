-- Prove2me | Definitions.hex_20.hex_17.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_LocalLanglandsExistence_KernelCond
-- name    : Development_WeilBound_CoreStatements_AutomorphicKernels_LocalLanglandsExistence_KernelCond
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-29T20:29:18.879577+00:00
-- url     : https://prove2.me/theorems/20171de9-d89c-5b58-91af-d5599feeaed9
-- title:
--   Kernel Cond
-- statement:
--   Definitions and structural lemmas for Kernel Cond, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/LocalLanglandsExistence/KernelCond.lean

import Definitions.hex_b4.hex_62.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__DeligneLocalConstants_6164282d955fb84b
import Definitions.hex_02.hex_94.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__PowFamIsDeligneMeas_ee55ad628f123fc7
import Definitions.hex_c3.hex_57.Def_GroundTheory_GlobalFields_TateThesis_HeckeChar
import Definitions.hex_b5.hex_6e.Def_GroundTheory_LocalFields_LocalZetaEpsilon
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_6f.hex_96.Thm_GlobalTheory_SmGL_isSmoothChar_of_isUnram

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
namespace PositivityTheory.Pf1.LocalLanglands.KernelCondition
section Kernel
variable {Ω : Type} [Field Ω] {A : ValuationSubring Ω}
def KernelCond {K : Type} [Field K] [NumberField K] [Algebra K Ω] [IsAlgClosure K Ω] {v : HeightOneSpectrum (𝓞 K)}
    (h : IsPlaceOver A v) (ψ : AddChar (v.adicCompletion K) Circle) : Prop :=
  ∀ (r : ℕ) (L : Fin r → Type) [∀ i, Field (L i)] [∀ i, NumberField (L i)] [∀ i, Algebra (L i) Ω]
    [∀ i, IsAlgClosure (L i) Ω] [∀ i, Algebra K (L i)] [∀ i, IsScalarTower K (L i) Ω]
    (v' : ∀ i, HeightOneSpectrum (𝓞 (L i))) (h' : ∀ i, IsPlaceOver A (v' i)), (∀ i, IsLocalExt (L i) h) →
    ∀ (ψ' : ∀ i, AddChar ((v' i).adicCompletion (L i)) Circle), (∀ i, Continuous (ψ' i)) →
    (∀ i (z : L i), ψ' i (algebraMap (L i) _ z) = ψ (algebraMap K _ (Algebra.trace K (L i) z))) →
    ∀ (a : ∀ i, Weil (h' i) →* ((v' i).adicCompletion (L i))ˣ) (ha : ∀ i, IsLocalArtin (h' i) (a i))
      (χ : ∀ i, ((v' i).adicCompletion (L i))ˣ →* ℂˣ) (hχ : ∀ i, IsSmoothChar (χ i)) (c : Fin r → ℤ)
      (x x₀ : Fin r → WD h),
      (∀ i, Induces (WD.lpOfChar (h' i) ((χ i).comp (a i)) ((ha i).smooth (hχ i))) (x i)) →
      (∀ i, Induces (WD.lpOfChar (h' i) ((1 : ((v' i).adicCompletion (L i))ˣ →* ℂˣ).comp (a i))
        ((ha i).smooth (isSmoothChar_of_isUnram fun _ _ => rfl))) (x₀ i)) →
      (∀ σ, ∏ i, (x i).charPol σ ^ (c i).toNat * (x₀ i).charPol σ ^ (-c i).toNat =
        ∏ i, (x₀ i).charPol σ ^ (c i).toNat * (x i).charPol σ ^ (-c i).toNat) →
      ∀ (t : ℝ) (e e₀ : Fin r → ℂ), 0 < t → (∀ i, IsTateMeas (ψ' i) t (χ i) (e i)) →
        (∀ i, IsTateMeas (ψ' i) t 1 (e₀ i)) → ∏ i, (e i / e₀ i) ^ (c i) = 1
end Kernel
end PositivityTheory.Pf1.LocalLanglands.KernelCondition
end


