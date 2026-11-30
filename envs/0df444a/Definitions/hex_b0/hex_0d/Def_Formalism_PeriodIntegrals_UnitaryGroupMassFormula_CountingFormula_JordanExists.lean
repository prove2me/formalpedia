-- Prove2me | Definitions.hex_b0.hex_0d.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_JordanExists
-- name    : Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_JordanExists
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-28T12:12:56.939651+00:00
-- url     : https://prove2.me/theorems/b00d39ca-ed51-4bac-9d9b-d8a2e3c47d6d
-- title:
--   Jordan Exists
-- statement:
--   Definitions and structural lemmas for Jordan Exists, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CountingFormula/JordanExists.lean

import Mathlib
import Definitions.hex_7b.hex_43.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_DifferentIdealPowers
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_5f.hex_33.Thm_Formalism_HermitianLattices_Ext_L3_HU_Ent_det

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Module IsDedekindDomain Formalism.L2.SG.Pf.Cnt
open Classical
noncomputable section
namespace PI.UnitaryGroupMassFormula.CntFormula.R6
open Formalism.HermitianLattices.Ext.L3
def JordanExists : Prop :=
  ∀ (K F V ι : Type) [Field K] [NumberField K] [StarRing K] [Field F] [NumberField F] [Algebra F K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V] [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V] [Fintype ι]
    [DecidableEq ι]
    (h : V →ₗ⋆[K] V →ₗ[K] K) (X : Submodule K V) (x : ι → V)
    (𝔞 : ι → FractionalIdeal (nonZeroDivisors (𝓞 K)) K),
    Formalism.HermitianLatticesTheory.IsCMUnram K → IsFixF K F → Module.finrank F K = 2 → h.IsSymm →
    (∀ i, ∀ a ∈ (𝔞 i : Submodule (𝓞 K) K), star a ∈ (𝔞 i : Submodule (𝓞 K) K)) → (∀ i, 𝔞 i ≠ 0) →
    LinearIndependent K x → Submodule.span K (Set.range x) = X → (gram h x).det ≠ 0 →
    Formalism.HermitianLatticesTheory.IsIntegralLat h (pbLat x 𝔞) →
    ∀ 𝔭 : Ideal (𝓞 F), 𝔭.IsMaximal → ∃ b a, IsJordanIn h X (pbLat x 𝔞) 𝔭 b a
def DetLocal : Prop :=
  ∀ (K F V ι : Type) [Field K] [NumberField K] [StarRing K] [Field F] [NumberField F] [Algebra F K]
    [AddCommGroup V] [Module K V] [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V] [Fintype ι] [DecidableEq ι]
    (h : V →ₗ⋆[K] V →ₗ[K] K) (X : Submodule K V) (x : ι → V)
    (𝔞 : ι → FractionalIdeal (nonZeroDivisors (𝓞 K)) K), IsFixF K F →
    (∀ i, ∀ a ∈ (𝔞 i : Submodule (𝓞 K) K), star a ∈ (𝔞 i : Submodule (𝓞 K) K)) → (∀ i, 𝔞 i ≠ 0) →
    LinearIndependent K x → Submodule.span K (Set.range x) = X → (gram h x).det ≠ 0 →
    ∀ (𝔭 : Ideal (𝓞 F)) (b : Fin (finrank K X) → V) (a : Fin (finrank K X) → 𝓞 F), 𝔭.IsMaximal →
      IsJordanIn h X (pbLat x 𝔞) 𝔭 b a →
      ∀ P : HeightOneSpectrum (𝓞 K), P.asIdeal.comap (algebraMap (𝓞 F) (𝓞 K)) = 𝔭 →
        FractionalIdeal.count K P ((∏ i, 𝔞 i ^ 2) *
            FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 K)) (gram h x).det) =
          FractionalIdeal.count K P
            (FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 K)) (algebraMap F K (∏ j, ((a j : 𝓞 F) : F))))
def CountExt : Prop :=
  ∀ (K F : Type) [Field K] [NumberField K] [Field F] [NumberField F] [Algebra F K] (n : ℕ)
    (𝔭 : Ideal (𝓞 F)) (P : HeightOneSpectrum (𝓞 K)) (α : Fin n → 𝓞 F), 𝔭.IsMaximal →
    P.asIdeal.comap (algebraMap (𝓞 F) (𝓞 K)) = 𝔭 → (∀ j, α j ≠ 0) →
    FractionalIdeal.count K P
        (FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 K)) (algebraMap F K (∏ j, ((α j : 𝓞 F) : F)))) =
      ((P.asIdeal.ramificationIdx (𝓞 F) * ∑ j, vF 𝔭 (α j) : ℕ) : ℤ)
def NormAssembly : Prop :=
  ∀ (K F : Type) [Field K] [NumberField K] [Field F] [NumberField F] [Algebra F K],
    Module.finrank F K = 2 →
    ∀ (J : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) (w : Ideal (𝓞 F) → ℕ), J ≠ 0 →
    (∀ (𝔭 : Ideal (𝓞 F)) (P : HeightOneSpectrum (𝓞 K)), 𝔭.IsMaximal →
      P.asIdeal.comap (algebraMap (𝓞 F) (𝓞 K)) = 𝔭 →
        FractionalIdeal.count K P J = ((P.asIdeal.ramificationIdx (𝓞 F) * w 𝔭 : ℕ) : ℤ)) →
    (∏' 𝔭 : {𝔭 : Ideal (𝓞 F) // 𝔭.IsMaximal}, (Ideal.absNorm 𝔭.1 : ℝ) ^ w 𝔭.1) ^ 2 =
      (FractionalIdeal.absNorm J : ℝ)
end PI.UnitaryGroupMassFormula.CntFormula.R6


