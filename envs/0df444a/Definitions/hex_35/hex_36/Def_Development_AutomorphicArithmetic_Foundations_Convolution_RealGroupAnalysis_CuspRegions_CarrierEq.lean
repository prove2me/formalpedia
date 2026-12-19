-- Prove2me | Definitions.hex_35.hex_36.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_CuspRegions_CarrierEq
-- name    : Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_CuspRegions_CarrierEq
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-19T01:55:52.013368+00:00
-- url     : https://prove2.me/theorems/35364a5f-b2da-5beb-bb52-3e099184e24c
-- title:
--   Carrier Eq
-- statement:
--   Definitions and structural lemmas for Carrier Eq, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/RealGroupAnalysis/CuspRegions/CarrierEq.lean

import Definitions.hex_03.hex_77.Def_Development_AutomorphicArithmetic_Foundations_Convolution_CentreSplitting_DefsObj
import Definitions.hex_72.hex_f7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_FoundBridge
import Definitions.hex_8e.hex_06.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_RTwist
import Theorems.hex_b6.hex_5b.Thm_Formalism_HN_twist
import Theorems.hex_f4.hex_67.Thm_GlobalTheory_CuspRep_CG_IsCsd_twist
import Theorems.hex_1d.hex_91.Thm_GlobalTheory_FrobInj_sat
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_56.hex_09.Thm_GroundTheory_Automorphic_UnitaryRep_IsInvariant_topologicalClosure
import Theorems.hex_38.hex_13.Thm_GroundTheory_Global_RayClassGroup_finite
import Theorems.hex_3d.hex_7e.Thm_ReciprocityTheory_L2DbarEstimates_Ck_re
import Theorems.hex_4a.hex_68.Thm_UpperTheory_V_TR_CuspSub_HasSat_twist
import Theorems.hex_00.hex_09.Thm_UpperTheory_V_ThmBab_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField IsDedekindDomain
open GroundTheory.Automorphic GroundTheory.Automorphic.Reduction GroundTheory.Automorphic.RightCosetSpace
open GroundTheory.Automorphic.AutomorphicForm GroundTheory.Automorphic.CuspidalSpectrum
open GlobalTheory.CuspRep (GA Af Ad finGL locGL)
open UpperTheory.ConvolutionTheory.C UpperTheory.ConvolutionTheory.Dp UpperTheory.V
namespace UpperTheory.ConvolutionTheory.Dr
structure Carries {E : Type} [Field E] [NumberField E] [IsTotallyReal E] {n : ℕ} (μ : Measure (normOneGL E n)) [μ.IsHaarMeasure]
    (π : TR.CuspSub E n) (V : Submodule ℂ (LL μ)) : Prop where
  summand : IsSummand μ V
  carrier_eq : Fb.carrier π = formsIn μ V
def ExCusp : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] [IsTotallyReal E] (n : ℕ) (μ : Measure (normOneGL E n)) [μ.IsHaarMeasure]
    (V : Submodule ℂ (LL μ)), IsSummand μ V → ∃! π : TR.CuspSub E n, Carries μ π V
def ExSummand : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] [IsTotallyReal E] (n : ℕ) (μ : Measure (normOneGL E n)) [μ.IsHaarMeasure]
    (π : TR.CuspSub E n) (V : Submodule ℂ (LL μ)),
    Carries μ π V ↔ Fb.carrier π ≤ centralCuspForms E n ∧ V = ((Fb.carrier π).map (clsL μ)).topologicalClosure
def ExTwist : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] [IsTotallyReal E] (n : ℕ) (μ : Measure (normOneGL E n)) [μ.IsHaarMeasure]
    (π : TR.CuspSub E n), 1 ≤ n → ∃ χ : Formalism.L2.Host.HChar E,
      (∃ s : ℂ, ∀ x, ((χ.1 x : ℂˣ) : ℂ) = (((GroundTheory.Global.IdeleGroup.ideleModule E x).1 : ℝ) : ℂ) ^ s) ∧
      ∃ V, Carries μ (π.twist χ) V
def LocEmb : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] [IsTotallyReal E] (n : ℕ) (μ : Measure (normOneGL E n)) [μ.IsHaarMeasure]
    (π : TR.CuspSub E n) (V : Submodule ℂ (LL μ)) (h : Carries μ π V), ∃ J : π.V →ₗ[ℂ] V, Function.Injective J ∧ DenseRange J ∧
      (∀ ψ : Fb.carrier π, (J (Fb.carrierEq π ψ)).1 = clsL μ ψ.1) ∧
      ∀ w g φ, J (π.locRep w g φ) = locOn h.summand w g (J φ)
def SatIff : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] [IsTotallyReal E] (n : ℕ) (μ : Measure (normOneGL E n)) [μ.IsHaarMeasure]
    (π : TR.CuspSub E n) (V : Submodule ℂ (LL μ)) (h : Carries μ π V) (w : HeightOneSpectrum (𝓞 E)) (B : Multiset ℂˣ),
    (UpperTheory.CBC.Cusp.re π).sat w B ↔ GlobalTheory.LFun.HasSatGL w (locOn h.summand w) B
def SSatIff : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] [IsTotallyReal E] (n : ℕ) (μ : Measure (normOneGL E n)) [μ.IsHaarMeasure]
    (π : TR.CuspSub E n) (V : Submodule ℂ (LL μ)), Carries μ π V → ∀ (w : Pl E) (B : Multiset ℂ),
    SSat μ V w B ↔ ∃ B' : Multiset ℂˣ, B = B'.map (fun b : ℂˣ => (b : ℂ)) ∧ (UpperTheory.CBC.Cusp.re π).sat w B'
def LocFlath : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] [IsTotallyReal E] (n : ℕ) (π : TR.CuspSub E n)
    (D : AdelicDecomposition (Fb.toModule π)) (w : HeightOneSpectrum (𝓞 E)) σ,
    (UpperTheory.CBC.Cusp.re π).locComp w σ ↔ Nonempty (σ.ρ.Equiv (D.finite.π w))
def LocIff : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] [IsTotallyReal E] (n : ℕ) (μ : Measure (normOneGL E n)) [μ.IsHaarMeasure]
    (π : TR.CuspSub E n) (V : Submodule ℂ (LL μ)) (h : Carries μ π V) (w : HeightOneSpectrum (𝓞 E)) σ,
    (UpperTheory.CBC.Cusp.re π).locComp w σ ↔ ∃ f : σ.V →ₗ[ℂ] V, f ≠ 0 ∧ ∀ g x, f (σ.ρ g x) = locOn h.summand w g (f x)
def SelfTwIso : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] [IsTotallyReal E] (n : ℕ) (π : TR.CuspSub E n) (η : Formalism.L2.Host.HChar E),
    (∀ᶠ v : HeightOneSpectrum (𝓞 E) in Filter.cofinite, η.UnrAt v ∧ ∃ B, π.HasSat v B ∧ π.HasSat v (B.map (· * η.val v))) →
    (π.twist η).Iso π
end UpperTheory.ConvolutionTheory.Dr
end


