-- Prove2me | Definitions.hex_5d.hex_19.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsEqOfNatCastMulMem_7c3df9e4aa44986b
-- name    : P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsEqOfNatCastMulMem_7c3df9e4aa44986b
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-28T12:07:58.793418+00:00
-- url     : https://prove2.me/theorems/5d195d45-02eb-44bd-8936-c963bdbb7a74
-- title:
--   Exists Eq Of Nat Cast Mul Mem
-- statement:
--   Definitions and structural lemmas for Exists Eq Of Nat Cast Mul Mem, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/Divisors₂/ExistsEqOfNatCastMulMem.lean

import Mathlib
import Definitions.hex_2f.hex_33.Def_ReciprocityTheory_NeutralLocalFields_Reciprocity
import Definitions.hex_c1.hex_cf.Def_Development_AbelianVarietyTheory_PublishedTheorems_GlobalTheta_ExistsMemIdealInvariants
import Definitions.hex_31.hex_87.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsUniqueIdeleOfLinearEquivQuotientLocal
import Definitions.hex_29.hex_22.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GalStarComplexMultiplicationPoints
import Definitions.hex_09.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_ExistsLineOfAddAddEqZero
import Definitions.hex_a5.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsConjLattice
import Definitions.hex_af.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ConjugateCurveDatumLatticeIsCurveLattice
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_ed.hex_f1.Thm_Formalism_GradedWeylDivisibility_CoeffHom_gen

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Neutral.B1 GlobalTheory.Idele GlobalTheory.ConjPoint Filter
open scoped nonZeroDivisors IntermediateField Topology
noncomputable section
namespace GlobalTheory.EllipticCM
def IsAnalyticIso {X : WeierstrassCurve ℂ} {Λ : AddSubgroup ℂ}
    (ξ : (ℂ ⧸ Λ) ≃+ X.toAffine.Point) : Prop :=
  ∀ z ∉ Λ, ∃ f g : ℂ → ℂ, AnalyticAt ℂ f z ∧ AnalyticAt ℂ g z ∧
    ∀ᶠ w in 𝓝 z, ∃ h, ξ (w : ℂ) = .some (f w) (g w) h
section Defs
variable {K : Type} [Field K] [NumberField K] [Algebra K ℂ]
def idealSub (𝔞 : FractionalIdeal (𝓞 K)⁰ K) : AddSubgroup ℂ :=
  (𝔞 : Submodule (𝓞 K) K).toAddSubgroup.map (algebraMap K ℂ).toAddMonoidHom
def torsionIncl (𝔞 : FractionalIdeal (𝓞 K)⁰ K) :
    (K ⧸ (𝔞 : Submodule (𝓞 K) K)) →+ (ℂ ⧸ idealSub 𝔞) :=
  QuotientAddGroup.map _ _ (algebraMap K ℂ).toAddMonoidHom fun x hx => ⟨x, hx, rfl⟩
def Transports (σ : ℂ ≃ₐ[K] ℂ) (t : (IsDedekindDomain.FiniteAdeleRing (𝓞 K) K)ˣ)
    {X : WeierstrassCurve ℂ} {𝔞 : FractionalIdeal (𝓞 K)⁰ K} (h𝔞 : 𝔞 ≠ 0)
    (ξ : (ℂ ⧸ idealSub 𝔞) ≃+ X.toAffine.Point) : Prop :=
  ∃! ξ' : (ℂ ⧸ idealSub (t⁻¹ • 𝔞)) ≃+ (X.map (σ : ℂ →+* ℂ)).toAffine.Point,
    IsAnalyticIso ξ' ∧ ∀ x : K ⧸ (𝔞 : Submodule (𝓞 K) K),
      mapPoint X (σ : ℂ →+* ℂ) (ξ (torsionIncl 𝔞 x)) =
        ξ' (torsionIncl (t⁻¹ • 𝔞) (mulEquiv t⁻¹ h𝔞 rfl x))
def RestrictsTo (σ : ℂ ≃ₐ[K] ℂ) (a : Field.absoluteGaloisGroupAbelianization K) : Prop :=
  ∃ (ι : AlgebraicClosure K →ₐ[K] ℂ) (g : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K),
    (∀ x, σ (ι x) = ι (g x)) ∧ toAb K g = a
def finitePart (s : Ideles K) : (IsDedekindDomain.FiniteAdeleRing (𝓞 K) K)ˣ :=
  Units.map (MonoidHom.snd (InfiniteAdeleRing K) (IsDedekindDomain.FiniteAdeleRing (𝓞 K) K)) s
end Defs
end GlobalTheory.EllipticCM
namespace GlobalTheory.Published
open GlobalTheory.EllipticCM
def EllipticMainTheoremCM : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [IsTotallyComplex K] [Algebra K ℂ],
    Module.finrank ℚ K = 2 →
    ∀ Art : IdeleClassGroup K →* Field.absoluteGaloisGroupAbelianization K,
      IsGlobalArtinMap K Art →
    ∀ (σ : ℂ ≃ₐ[K] ℂ) (s : Ideles K), RestrictsTo σ (Art (QuotientGroup.mk s)) →
    ∀ (X : WeierstrassCurve ℂ) [X.IsElliptic] (𝔞 : FractionalIdeal (𝓞 K)⁰ K) (h𝔞 : 𝔞 ≠ 0)
      (ξ : (ℂ ⧸ idealSub 𝔞) ≃+ X.toAffine.Point), IsAnalyticIso ξ →
      Transports σ (finitePart s) h𝔞 ξ
def HilbertClassFieldJ : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [IsTotallyComplex K] [Algebra K ℂ],
    Module.finrank ℚ K = 2 →
    ∀ L₀ : PeriodPair, IsIdealLattice (K := K) 1 L₀ →
      IsHilbertClassField K⟮(latticeCurve L₀).j⟯ ∧
      Module.finrank K K⟮(latticeCurve L₀).j⟯ = classNumber K ∧
      (∀ (𝔞 𝔟 : (FractionalIdeal (𝓞 K)⁰ K)ˣ) (L L' : PeriodPair),
        IsIdealLattice 𝔞 L → IsIdealLattice 𝔟 L' →
        ((latticeCurve L).j = (latticeCurve L').j ↔ ClassGroup.mk K 𝔞 = ClassGroup.mk K 𝔟)) ∧
      (idealInvariants K).ncard = classNumber K ∧
      Set.range (fun g : K⟮(latticeCurve L₀).j⟯ ≃ₐ[K] K⟮(latticeCurve L₀).j⟯ =>
        (g (IntermediateField.AdjoinSimple.gen K (latticeCurve L₀).j) : ℂ)) = idealInvariants K
end GlobalTheory.Published
namespace GlobalTheory.EllipticCM
open WeierstrassCurve
section Analytic
variable {X : WeierstrassCurve ℂ} {Λ : AddSubgroup ℂ} {L : PeriodPair} {C : VariableChange ℂ}
end Analytic
section Ideals
variable {K : Type} [Field K] [NumberField K] [Algebra K ℂ]
end Ideals
end GlobalTheory.EllipticCM


