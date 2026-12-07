-- Prove2me | solution 1 for PositivityTheory.Pf1.LocalLanglands.HeckeKernelConditions.RootOfUnityValuation.eig_isCls
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T08:10:35.723491+00:00
-- url     : https://prove2.me/submissions/ffb347c9-7a8b-4182-9d00-7de29522147e

import Definitions.hex_20.hex_17.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_LocalLanglandsExistence_KernelCond
import Definitions.hex_43.hex_a5.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_LocalLanglandsExistence_KernelCondGlob
import Definitions.hex_0c.hex_80.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_LocalLanglandsExistence_HasExponentMulOfIsUnram
import Definitions.hex_c5.hex_3b.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_LocalLanglandsExistence_LaurentMonomialEqOneOfCircle
import Definitions.hex_53.hex_4f.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_LocalLanglandsExistence_KernelCondTwCircleOfRootsOfUnity
import Definitions.hex_78.hex_40.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_LocalLanglandsExistence_ExistsPowEqOneOfValuationEqOne
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_9b.hex_ce.Thm_GlobalTheory_SmGL_unrChar_apply
import Theorems.hex_c7.hex_c3.Thm_GlobalTheory_WeilDeligne_unrChar_apply
import Theorems.hex_27.hex_c4.Thm_GlobalTheory_WeilRestrict_resWeil_apply
import Theorems.hex_e0.hex_3f.Thm_PositivityTheory_Pf1_LocalLanglands_HeckeKernelConditions_eig_pow_of_induces
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.WeilDeligne.unrChar_apply



set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain ValuativeRel Formalism.ConjugateSelfDual ReciprocityTheory.Gal
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL GlobalTheory.WeilDeligne GlobalTheory.LocLanglands
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open PositivityTheory PositivityTheory.Pf1 PositivityTheory.Pf1.LocalLanglands PositivityTheory.Pf1.LocalLanglands.HeckeKernelConditions
open PositivityTheory.Pf1.LocalLanglands.HeckeKernelConditions.RootOfUnityValuation
open GlobalTheory.WeilRestrict Polynomial
variable {Ω : Type} [Field Ω] {A : ValuationSubring Ω}
  {K L : Type} [Field K] [NumberField K] [Algebra K Ω] [IsAlgClosure K Ω]
  [Field L] [NumberField L] [Algebra L Ω] [IsAlgClosure L Ω] [Algebra K L] [IsScalarTower K L Ω]
  {v : HeightOneSpectrum (𝓞 K)} {v' : HeightOneSpectrum (𝓞 L)}
namespace PositivityTheory.Pf1.LocalLanglands.HeckeKernelConditions.RootOfUnityValuation
theorem _root_.solution (h : IsPlaceOver A v) (h' : IsPlaceOver A v') {a : Weil h' →* (v'.adicCompletion L)ˣ}
    (χ φ : (v'.adicCompletion L)ˣ →* ℂˣ) (hφ : IsOfFinOrder φ) (z : ℂˣ)
    (hdec : ∀ (σ' : Weil h') (σ : Weil h), (∀ w : Ω, (σ : G K Ω) w = (σ' : G L Ω) w) →
      χ (a σ') = φ (a σ') * GlobalTheory.WeilDeligne.unrChar h z σ)
    (hs : IsSmooth (χ.comp a)) {y : WD h} (hy : Induces (WD.lpOfChar h' (χ.comp a) hs) y) (σ : Weil h) :
    ∀ μ ∈ y.eig σ, IsCls (deg σ) z μ := by
  obtain ⟨N, hN, hN'⟩ := eig_pow_of_induces h h' _ _ hy σ
  obtain ⟨M, hM, hφM⟩ := hφ.exists_pow_eq_one
  intro μ hμ
  obtain ⟨τ, hτd, hτ⟩ := hN' μ hμ
  rw [MonoidHom.comp_apply, hdec τ (resWeil h h' τ) (fun w => resWeil_apply h h' τ w),
    GlobalTheory.WeilDeligne.unrChar_apply, hτd] at hτ
  have e1 : ((φ (a τ)) ^ M : ℂˣ) = 1 := by rw [← MonoidHom.pow_apply, hφM]; rfl
  refine ⟨N * M, Nat.mul_pos hN hM, ?_⟩
  rw [pow_mul, hτ, ← Units.val_pow_eq_pow_val, mul_pow, e1, one_mul, ← zpow_natCast, ← zpow_mul,
    show ((N * M : ℕ) : ℤ) * deg σ = (N : ℤ) * deg σ * (M : ℤ) by push_cast; ring]
end PositivityTheory.Pf1.LocalLanglands.HeckeKernelConditions.RootOfUnityValuation
