-- Prove2me | Definitions.hex_7a.hex_8d.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GramFibrationFormulas_SiegelWeilFiniteVolumeCase
-- name    : Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GramFibrationFormulas_SiegelWeilFiniteVolumeCase
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-28T16:30:54.255408+00:00
-- url     : https://prove2.me/theorems/7a8d2e89-db8e-579f-9b60-bb41037577ec
-- title:
--   Siegel Weil Finite Volume Case
-- statement:
--   Definitions and structural lemmas for Siegel Weil Finite Volume Case, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/GramFibrationFormulas/SiegelWeilFiniteVolumeCase.lean

import Definitions.hex_05.hex_64.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GramFibrationFormulas_LocalInductionFinitePlace
import Definitions.hex_ec.hex_44.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GramFibrationFormulas_AdelicVectorDecomposition
import Definitions.hex_9d.hex_3a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GramFibrationFormulas_WeilRepresentationIrreducible
import Definitions.hex_d5.hex_b9.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GramFibrationFormulas_SL2AdelicReductionTheory
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct ENNReal
open MeasureTheory NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
noncomputable section
namespace PI.GramFibrationFormulas
def FinVolAll : Prop :=
  ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E),
    IsCMExt F E σ → ∀ (M : ℕ) (J : Matrix (Fin M) (Fin M) E), IsHermND σ J → FinVolH σ J
def SiegelWeilFibrationFormula : Prop :=
  ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E),
    IsCMExt F E σ → ∀ (M : ℕ) (J : Matrix (Fin M) (Fin M) E), IsHermND σ J → Formalism.MainNotions.StandardLattice.SW1a1 F E σ M J
def TgtSW1a2 : Prop :=
  ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E),
    IsCMExt F E σ → ∀ (M : ℕ) (J : Matrix (Fin M) (Fin M) E), IsHermND σ J → Formalism.MainNotions.StandardLattice.SW1a2 F E σ M J
def TgtSW1b1 : Prop :=
  ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E),
    IsCMExt F E σ → ∀ (M : ℕ) (J : Matrix (Fin M) (Fin M) E), IsHermND σ J → Formalism.MainNotions.StandardLattice.SW1b1 F E σ M J
def TgtSW1b2 : Prop :=
  ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E),
    IsCMExt F E σ → ∀ (M : ℕ) (J : Matrix (Fin M) (Fin M) E), IsHermND σ J → Formalism.MainNotions.StandardLattice.SW1b2 F E σ M J
def TgtSW1c1 : Prop :=
  ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E),
    IsCMExt F E σ → ∀ (M : ℕ) (J : Matrix (Fin M) (Fin M) E), IsHermND σ J → Formalism.MainNotions.StandardLattice.SW1c1 F E σ M J
def SiegelWeilVolumeFormula : Prop :=
  ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E),
    IsCMExt F E σ → ∀ (M : ℕ) (J : Matrix (Fin M) (Fin M) E), IsHermND σ J → Formalism.MainNotions.StandardLattice.SW1c3 F E σ M J
def IsDxDq0 {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {d M : ℕ}
    (b : Module.Basis (Fin d) F E) (σ : E →ₐ[F] E) (J : Matrix (Fin M) (Fin M) E) (ψ : AddChar (AF F) ℂ)
    (ν : Measure (Fin 1 → Fin M → AF F ⊗[F] E)) : Prop :=
  ν {X | ¬ (qR (AF F) σ J (X 0) = 0 ∧ FreeT (F := F) (E := E) (Ainf F) (projInf X) ∧
    (∀ v, FreeT (F := F) (E := E) (Fv F v) (projV v (projFin X))) ∧
    ∀ᶠ v in Filter.cofinite, projV v (projFin X) 0 ∈ X0int b σ J v)} = 0 ∧
  ∀ (μi : Measure (Fin 1 → Fin M → Ainf F ⊗[F] E)) (νi : Measure (Ainf F))
    (μv : ∀ v, Measure (Fin 1 → Fin M → Fv F v ⊗[F] E)) (νv : ∀ v, Measure (Fv F v)),
    SelfDual μi (fun X Y => psiInf F ψ (BR (Ainf F) σ J X Y)) → SelfDual νi (fun s t => psiInf F ψ (s * t)) →
    (∀ v, SelfDual (μv v) (fun X Y => psiV F ψ v (BR (Fv F v) σ J X Y))) →
    (∀ v, SelfDual (νv v) (fun s t => psiV F ψ v (s * t))) →
  ∀ (fi : Ainf F → Measure (Fin 1 → Fin M → Ainf F ⊗[F] E))
    (fv : ∀ v, Fv F v → Measure (Fin 1 → Fin M → Fv F v ⊗[F] E)),
    IsQFibInf σ J μi νi fi → (∀ v, IsQFib σ J v (μv v) (νv v) (fv v)) →
  ∀ Φ Φi Φv, IsPureL b Φ Φi Φv →
    ∫⁻ X, Φ X ∂ν = (∫⁻ X, Φi X ∂(fi 0)) * ∏' v, ∫⁻ X, Φv v X ∂(fv v 0)
def NullVectorSumFormula : Prop :=
  ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E),
    IsCMExt F E σ → ∀ (d M : ℕ) (b : Module.Basis (Fin d) F E) (J : Matrix (Fin M) (Fin M) E), IsHermND σ J →
    3 ≤ M → ∀ ψ : AddChar (AF F) ℂ, IsCharAF F ψ →
    ∀ ν : Measure (Fin 1 → Fin M → AF F ⊗[F] E), IsDxDq0 b σ J ψ ν →
    ∀ (μ : Measure (HA (AF F) σ J)) 𝓕, μ.IsHaarMeasure → IsFundamentalDomain (HFinIn (AF F) σ J) 𝓕 μ →
    ∀ Ψ : (Fin 1 → Fin M → AF F ⊗[F] E) → ℝ≥0∞, Measurable Ψ →
      meanL μ 𝓕 (fun h => ∑' x : {x : Fin 1 → Fin M → E | x 0 ≠ 0 ∧ hE σ J (x 0) (x 0) = 0},
        Ψ (h⁻¹ • ratTup (F := F) (AF F) (x : Fin 1 → Fin M → E))) = ∫⁻ y, Ψ y ∂ν
def SiegelWeilFiniteVolumeCase : Prop := FinVolAll → RationalPointsLattice → IsotropicLatticeCount → SiegelWeilFibrationFormula ∧ TgtSW1a2
def SiegelWeilDensityCase : Prop :=
  FinVolAll → RationalPointsLattice → SelfDualMeasuresExist → FiniteFibreMeasureFormula → ArchimedeanFibreFamily → GlobalDensityProductFormula → HermitianDilationFormula → NullVectorSumFormula → AnisotropicOrbitSurjective → UnitaryStabilizerQuotient →
    TgtSW1b1 ∧ TgtSW1b2 ∧ SiegelWeilVolumeFormula
def SiegelWeilPureFormCase : Prop :=
  FinVolAll → RationalPointsLattice → SelfDualMeasuresExist → GramMapFibreFamily → ArchimedeanGramFibreFamily → SiegelWeilPureFormula → SchwartzBruhatConvergence → TgtSW1c1
def SiegelWeilGlobalInduction : Prop :=
  FinVolAll → RationalPointsLattice → SelfDualMeasuresExist → GramMapFibreFamily → GramFibreFamilyUnique → HaarScalingGramMap → ArchimedeanGramFibreFamily → ArchimedeanHaarScaling → WittTransitivityFreeFrames → GoodPlaceOrthonormalLattice →
    AnisotropicOrbitSurjective → UnitaryStabilizerQuotient → OrbitUnfoldingFormula → FiniteFibreMeasureFormula → ArchimedeanFibreFamily → GlobalDensityProductFormula → HermitianDilationFormula → HermitianDiagonalization → LocalInductionFinitePlace → SiegelWeilPureFormula
end PI.GramFibrationFormulas


