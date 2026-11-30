-- Prove2me | Definitions.hex_e1.hex_37.Def_Development_AutomorphicSpectrum_Proofs_NonGaloisProofs_ExistsLimitOfCauchyAdicFiltration
-- name    : Development_AutomorphicSpectrum_Proofs_NonGaloisProofs_ExistsLimitOfCauchyAdicFiltration
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-28T07:14:28.295661+00:00
-- url     : https://prove2.me/theorems/e13724e2-3979-4069-babc-ef8d0efc5320
-- title:
--   Exists Limit Of Cauchy Adic Filtration
-- statement:
--   Definitions and structural lemmas for Exists Limit Of Cauchy Adic Filtration, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/NonGaloisProofs/ExistsLimitOfCauchyAdicFiltration.lean

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_d3.hex_f9.Def_Formalism_SharpRestriction_LevelLetterCocycles_ChainRows
import Definitions.hex_f9.hex_33.Def_Development_AutomorphicSpectrum_Definitions_NonGaloisLines_TopLine
import Definitions.hex_7a.hex_bc.Def_Development_AutomorphicSpectrum_Proofs_NonGaloisProofs_GoodOAdicCompleteCompactBasisStatement
import Definitions.hex_4c.hex_64.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsIntegralOfNormLeOne
import Definitions.hex_29.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CyclotomicCharacterPadicBasicProperties
import Definitions.hex_64.hex_d9.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ImportsMore
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism Formalism.ConjugateSelfDual Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations Module GlobalTheory.CompanionTheory.LocDual
noncomputable section
namespace GlobalTheory.CompanionTheory.LocDual.CobDetect
section Lim
variable {G : Type} [Group G] [TopologicalSpace G] {LL : Type} [Field LL] {O : Type} [CommRing O]
    [Algebra O LL] {V : Type} [AddCommGroup V] [Module LL V] [Module O V] [IsScalarTower O LL V]
    {ρ : Representation LL G V} (L : WeaklyAdmissibleFiltrations.Lattice (O := O) ρ) (ϖ : O)
abbrev pw (n : ℕ) : Submodule O ↥L.T := Ideal.span {ϖ ^ n} • ⊤
theorem mem_pw {n : ℕ} {x : ↥L.T} : x ∈ pw L ϖ n ↔ ∃ y : ↥L.T, x = ϖ ^ n • y := by
  rw [pw, Submodule.ideal_span_singleton_smul, Submodule.mem_smul_pointwise_iff_exists]
  constructor
  · rintro ⟨y, -, rfl⟩
    exact ⟨y, rfl⟩
  · rintro ⟨y, rfl⟩
    exact ⟨y, trivial, rfl⟩
theorem stable_pw (n : ℕ) : StableSub L (pw L ϖ n) := by
  intro g x hx
  obtain ⟨y, rfl⟩ := (mem_pw L ϖ).1 hx
  exact (mem_pw L ϖ).2 ⟨actT L g y, map_smul _ _ _⟩
theorem pw_succ_le (n : ℕ) : pw L ϖ (n + 1) ≤ pw L ϖ n := by
  intro x hx
  obtain ⟨y, rfl⟩ := (mem_pw L ϖ).1 hx
  exact (mem_pw L ϖ).2 ⟨ϖ • y, by rw [pow_succ, mul_smul]⟩
def proj (n : ℕ) : (↥L.T ⧸ pw L ϖ (n + 1)) →ₗ[O] (↥L.T ⧸ pw L ϖ n) :=
  Submodule.mapQ _ _ LinearMap.id (pw_succ_le L ϖ n)
def Sol (w : G × G → ↥L.T) (n : ℕ) (c : G → ↥L.T ⧸ pw L ϖ n) : Prop :=
  IsLocallyConstant c ∧ ∀ g h, actQ L _ (stable_pw L ϖ n) g (c h) - c (g * h) + c g =
    Submodule.Quotient.mk (w (g, h))
end Lim
section Adic
variable {O : Type} [CommRing O] (ϖ : O)
end Adic
section Cyc
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    (PD : PeriodData G Qp K₀ K B BdR)
    {LL : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL] {O : Type} [CommRing O] [Algebra O LL]
variable {PD} (L1 : WeaklyAdmissibleFiltrations.Lattice (O := O) (charRep (cycLL PD LL)))
theorem mem_T (hT : L1.T = LinearMap.range (Algebra.linearMap O LL)) {y : LL} :
    y ∈ L1.T ↔ ∃ o : O, algebraMap O LL o = y := by
  rw [hT]
  rfl
def eT (hT : L1.T = LinearMap.range (Algebra.linearMap O LL))
    (hinj : Function.Injective (algebraMap O LL)) : O ≃ₗ[O] ↥L1.T :=
  LinearEquiv.ofBijective
    (LinearMap.codRestrict L1.T (Algebra.linearMap O LL) fun o => (mem_T L1 hT).2 ⟨o, rfl⟩)
    ⟨fun a b h => hinj (congrArg Subtype.val h), fun y => by
      obtain ⟨o, ho⟩ := (mem_T L1 hT).1 y.2
      exact ⟨o, Subtype.ext ho⟩⟩
end Cyc
end GlobalTheory.CompanionTheory.LocDual.CobDetect


