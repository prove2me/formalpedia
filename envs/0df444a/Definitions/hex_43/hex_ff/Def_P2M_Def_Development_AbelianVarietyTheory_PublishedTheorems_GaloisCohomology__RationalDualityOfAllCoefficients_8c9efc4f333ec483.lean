-- Prove2me | Definitions.hex_43.hex_ff.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__RationalDualityOfAllCoefficients_8c9efc4f333ec483
-- name    : P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__RationalDualityOfAllCoefficients_8c9efc4f333ec483
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-27T13:03:32.048102+00:00
-- url     : https://prove2.me/theorems/43ffc6c9-5b10-4d47-a2cf-eb80323cb157
-- title:
--   Rational Duality Of All Coefficients
-- statement:
--   Definitions and structural lemmas for Rational Duality Of All Coefficients, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/GaloisCohomology₂/RationalDualityOfAllCoefficients.lean

import Mathlib
import Definitions.hex_5c.hex_d0.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocCoh
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.Published
open Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N Formalism.BasicNotions Formalism.BasicNotions.Loc Module
namespace BlochKato
variable {l : ℕ} [Fact l.Prime]
    {G : Type} [Group G] [TopologicalSpace G] {K₀ K : Type} [Field K₀] [Field K]
    [Algebra ℚ_[l] K₀] [Algebra ℚ_[l] K] [Algebra K₀ K] [IsScalarTower ℚ_[l] K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra ℚ_[l] B] [Algebra K₀ B] [IsScalarTower ℚ_[l] K₀ B]
    [Algebra ℚ_[l] BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower ℚ_[l] K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower ℚ_[l] K₀ BdR]
    (PD : PeriodData G ℚ_[l] K₀ K B BdR)
def DimFormula : Prop :=
  ∀ (V : Type) [AddCommGroup V] [Module ℚ_[l] V] [FiniteDimensional ℚ_[l] V]
    [TopologicalSpace V] [IsModuleTopology ℚ_[l] V] [ContinuousAdd V] [ContinuousConstSMul ℚ_[l] V]
    (ρ : Representation ℚ_[l] G V), (∀ x, Continuous fun g => ρ g x) → IsDR PD ρ →
    FiniteDimensional ℚ_[l] (FiniteCohomology PD ρ) ∧
    (finrank ℚ_[l] (FiniteCohomology PD ρ) : ℤ) = finrank ℚ_[l] ↥(H0V ρ) +
      ((finrank ℚ_[l] ↥(DdR PD ρ) : ℤ) -
        finrank ℚ_[l] ↥(DdR PD ρ ⊓ FilV PD (LL := ℚ_[l]) (V := V) 0))
def RationalDuality : Prop :=
  ∀ (V : Type) [AddCommGroup V] [Module ℚ_[l] V] [FiniteDimensional ℚ_[l] V]
    [TopologicalSpace V] [IsModuleTopology ℚ_[l] V] [ContinuousAdd V] [ContinuousConstSMul ℚ_[l] V]
    (V' : Type) [AddCommGroup V'] [Module ℚ_[l] V'] [FiniteDimensional ℚ_[l] V']
    [TopologicalSpace V'] [IsModuleTopology ℚ_[l] V'] [ContinuousAdd V'] [ContinuousConstSMul ℚ_[l] V']
    (ρ : Representation ℚ_[l] G V) (ρ' : Representation ℚ_[l] G V') (P : V →ₗ[ℚ_[l]] V' →ₗ[ℚ_[l]] ℚ_[l]),
    (∀ x, Continuous fun g => ρ g x) → (∀ y, Continuous fun g => ρ' g y) →
    IsDR PD ρ → IsDual1 PD ρ ρ' P →
    (∀ a ∈ continuousCocycles ρ, (a ∈ finiteCocycles PD ρ ↔ ∀ b ∈ finiteCocycles PD ρ', CobL PD (cupL ρ' P a b))) ∧
    (∀ b ∈ continuousCocycles ρ', (b ∈ finiteCocycles PD ρ' ↔ ∀ a ∈ finiteCocycles PD ρ, CobL PD (cupL ρ' P a b)))
def IntegralDuality : Prop :=
  ∀ L1 : Lattice (O := ℤ_[l]) (charRep (cycLL PD ℚ_[l])),
    L1.T = LinearMap.range (Algebra.linearMap ℤ_[l] ℚ_[l]) →
  ∀ (V : Type) [AddCommGroup V] [Module ℚ_[l] V] [Module ℤ_[l] V] [IsScalarTower ℤ_[l] ℚ_[l] V]
    [FiniteDimensional ℚ_[l] V]
    [TopologicalSpace V] [IsModuleTopology ℚ_[l] V] [ContinuousAdd V] [ContinuousConstSMul ℚ_[l] V]
    (V' : Type) [AddCommGroup V'] [Module ℚ_[l] V'] [Module ℤ_[l] V'] [IsScalarTower ℤ_[l] ℚ_[l] V']
    [FiniteDimensional ℚ_[l] V']
    [TopologicalSpace V'] [IsModuleTopology ℚ_[l] V'] [ContinuousAdd V'] [ContinuousConstSMul ℚ_[l] V']
    (ρ : Representation ℚ_[l] G V) (ρ' : Representation ℚ_[l] G V')
    (L : Lattice (O := ℤ_[l]) ρ) (L' : Lattice (O := ℤ_[l]) ρ') (P : V →ₗ[ℚ_[l]] V' →ₗ[ℚ_[l]] ℚ_[l]),
    (∀ x, Continuous fun g => ρ g x) → (∀ y, Continuous fun g => ρ' g y) →
    IsDR PD ρ → IsDualLat1 PD L L' P →
    (∀ c ∈ divisibleCocycles L', (c ∈ HfD PD L' ↔ ∀ d ∈ latticeFiniteCocycles PD L, CobO PD L1 (cupLD L' P d c))) ∧
    (∀ d ∈ latticeCocycles L, (d ∈ latticeFiniteCocycles PD L ↔
      ∀ c ∈ divisibleCocycles L', c ∈ HfD PD L' → CobO PD L1 (cupLD L' P d c)))
end BlochKato
def BlochKatoLocal : Prop :=
  ∀ (l : ℕ) [Fact l.Prime] (P : LocPrime l) (AI : LocAinf l P), LocTied l P AI → ∀ K : FinExt l,
    BlochKato.DimFormula (P.PD K) ∧ BlochKato.RationalDuality (P.PD K) ∧ BlochKato.IntegralDuality (P.PD K)
namespace BlochKato
variable {l : ℕ} [Fact l.Prime]
variable {G : Type} [Group G] [TopologicalSpace G] {K₀ K : Type} [Field K₀] [Field K]
    [Algebra ℚ_[l] K₀] [Algebra ℚ_[l] K] [Algebra K₀ K] [IsScalarTower ℚ_[l] K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra ℚ_[l] B] [Algebra K₀ B] [IsScalarTower ℚ_[l] K₀ B]
    [Algebra ℚ_[l] BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower ℚ_[l] K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower ℚ_[l] K₀ BdR]
    {PD : PeriodData G ℚ_[l] K₀ K B BdR}
end BlochKato
end GlobalTheory.Published


