-- Prove2me | Definitions.hex_97.hex_54.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanCoefficientNonzero_Development
-- name    : Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanCoefficientNonzero_Development
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T15:07:26.717051+00:00
-- url     : https://prove2.me/theorems/975487ff-25ff-53df-9acf-415009e91fb2
-- title:
--   Development
-- statement:
--   Definitions and structural lemmas for Development, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/ArchimedeanCoefficientNonzero/Development.lean

import Definitions.hex_0f.hex_70.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusCoefficientMemLp_BetaCut
import Definitions.hex_c6.hex_e3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DilationScalesHeisenbergMeasure
import Definitions.hex_ed.hex_32.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ConjugationInvarianceEverySetting
import Definitions.hex_dd.hex_60.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_IntegralZeroFrequencyInvariant
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_7b.hex_29.Thm_Formalism_MainNotions_InterlacingSignCuts_PSDK_prod
import Theorems.hex_61.hex_46.Thm_Formalism_NormUnitaryCountingLemmas_ShearCoefficients_CoeffHom_prod

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
open scoped InnerProductSpace ENNReal
noncomputable section
namespace PI.BICNZ
open Formalism.FourierDecayAlt.B Formalism.QuantumDeterminants Formalism.MainNotions.S.Pv.BetaCut
section defs
variable {k r : ℕ} {Wp Wq H : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp]
  [NormedAddCommGroup Wq] [InnerProductSpace ℂ Wq] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
def Lf (D : RealPlaceData k r Wp Wq) (σ : Mat k r → (H →L[ℂ] H)) (v : H) (ξ : Wp) (x : Mt k r × Mt k r) : ℂ :=
  ⟪ξ, D.π (Matrix.of x.1) ξ⟫_ℂ * ⟪σ (Matrix.of x.2 * Matrix.of x.1) v, v⟫_ℂ
def Rf (D : RealPlaceData k r Wp Wq) (σ : Mat k r → (H →L[ℂ] H)) (v' : H) (ξ' : Wq) (x : Mt k r × Mt k r) : ℂ :=
  ⟪ξ', D.π' (Matrix.of x.1)⁻¹ ξ'⟫_ℂ * ⟪v', σ (Matrix.of x.2 * Matrix.of x.1) v'⟫_ℂ
def H1 (D : RealPlaceData k r Wp Wq) (σ : Mat k r → (H →L[ℂ] H)) (v : H) (ξ : Wp) (x : Mt k r × Mt k r) (t : ℝ) : ℂ :=
  ((D.χ t * t ^ kap k r : ℝ) : ℂ) * Lf D σ v ξ (x.1, conjM (aDil k r t) x.2)
def H2 (D : RealPlaceData k r Wp Wq) (σ : Mat k r → (H →L[ℂ] H)) (v' : H) (ξ' : Wq) (x : Mt k r × Mt k r) (t : ℝ) : ℂ :=
  ((D.χ t * t ^ kap k r : ℝ) : ℂ) * Rf D σ v' ξ' (x.1, conjM (aDil k r t) x.2)
def I1 (D : RealPlaceData k r Wp Wq) (σ : Mat k r → (H →L[ℂ] H)) (v : H) (ξ : Wp) (x : Mt k r × Mt k r) : ℂ :=
  ∫ t : ℝ, H1 D σ v ξ x t * Complex.exp (Complex.I * ((lam k r D.z (Matrix.of x.2) * t : ℝ) : ℂ))
def I2 (D : RealPlaceData k r Wp Wq) (σ : Mat k r → (H →L[ℂ] H)) (v' : H) (ξ' : Wq) (x : Mt k r × Mt k r) : ℂ :=
  ∫ t : ℝ, H2 D σ v' ξ' x t * Complex.exp (Complex.I * ((-lam k r D.z' (Matrix.of x.2) * t : ℝ) : ℂ))
end defs
def PhiAt : Prop :=
  ∀ (k r : ℕ) (Wp Wq : Type) [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [FiniteDimensional ℂ Wp]
    [NormedAddCommGroup Wq] [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wq] (D : RealPlaceData k r Wp Wq)
    (ε : Fin (2 * r + k + 1) → Bool) (lm : Fin (2 * r + k + 1) → ℝ)
    (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (σ : Mat k r → (H →L[ℂ] H)),
    IsHCParam lm → PI.UpqRep.IsDSHpk k r ε lm σ →
    ∃ d : ℝ, 0 < d ∧ ∀ (v v' : H) (ξ : Wp) (ξ' : Wq) (p : SS k r), D.inSS p → ∀ t : ℝ × ℝ, 0 < t.1 → 0 < t.2 →
      Ph D (coefM σ v v' ξ ξ') (coefM σ v v' ξ ξ') (dilation₂ t p) =
        (d : ℂ)⁻¹ * Lf D σ v ξ (p.1.1, conjM (aDil k r t.1) p.1.2) * Rf D σ v' ξ' (p.2.1, conjM (aDil k r t.2) p.2.2)
def LeftProfileContDiffTwo : Prop :=
  ∀ (k r : ℕ) (Wp Wq : Type) [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [FiniteDimensional ℂ Wp]
    [NormedAddCommGroup Wq] [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wq] (D : RealPlaceData k r Wp Wq)
    (ε : Fin (2 * r + k + 1) → Bool) (lm : Fin (2 * r + k + 1) → ℝ)
    (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (σ : Mat k r → (H →L[ℂ] H)),
    IsHCParam lm → PI.UpqRep.IsDSHpk k r ε lm σ → ∀ (v : H) (ξ : Wp), v ∈ PI.UpqRep.smoothVecs (k := k) (r := r) σ →
    ∀ x : Mt k r × Mt k r, Matrix.of x.1 ∈ UWset k r D.z → Matrix.of x.2 ∈ Nset k r → ContDiff ℝ 2 (H1 D σ v ξ x)
def RightProfileContDiffTwo : Prop :=
  ∀ (k r : ℕ) (Wp Wq : Type) [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [FiniteDimensional ℂ Wp]
    [NormedAddCommGroup Wq] [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wq] (D : RealPlaceData k r Wp Wq)
    (ε : Fin (2 * r + k + 1) → Bool) (lm : Fin (2 * r + k + 1) → ℝ)
    (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (σ : Mat k r → (H →L[ℂ] H)),
    IsHCParam lm → PI.UpqRep.IsDSHpk k r ε lm σ → ∀ (v' : H) (ξ' : Wq), v' ∈ PI.UpqRep.smoothVecs (k := k) (r := r) σ →
    ∀ x : Mt k r × Mt k r, Matrix.of x.1 ∈ UWset k r D.z' → Matrix.of x.2 ∈ Nset k r → ContDiff ℝ 2 (H2 D σ v' ξ' x)
def BetaFactor : Prop :=
  ∀ (k r : ℕ) (Wp Wq : Type) [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [FiniteDimensional ℂ Wp]
    [NormedAddCommGroup Wq] [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wq] (D : RealPlaceData k r Wp Wq)
    (ε : Fin (2 * r + k + 1) → Bool) (lm : Fin (2 * r + k + 1) → ℝ)
    (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (σ : Mat k r → (H →L[ℂ] H)),
    IsHCParam lm → PI.UpqRep.IsDSHpk k r ε lm σ →
    ∃ d : ℝ, 0 < d ∧ ∀ (v v' : H) (ξ : Wp) (ξ' : Wq),
      v ∈ PI.UpqRep.smoothVecs (k := k) (r := r) σ → v' ∈ PI.UpqRep.smoothVecs (k := k) (r := r) σ →
      betaInf D (coefM σ v v' ξ ξ') (coefM σ v v' ξ ξ') =
        (d : ℂ)⁻¹ * (∫ x, I1 D σ v ξ x ∂(D.μW.prod D.μN)) * (∫ x, I2 D σ v' ξ' x ∂(D.μW'.prod D.μN))
def LeftLimit : Prop :=
  ∀ (k r : ℕ) (Wp Wq : Type) [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [FiniteDimensional ℂ Wp]
    [NormedAddCommGroup Wq] [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wq] (D : RealPlaceData k r Wp Wq)
    (ε : Fin (2 * r + k + 1) → Bool) (lm : Fin (2 * r + k + 1) → ℝ)
    (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (σ : Mat k r → (H →L[ℂ] H)),
    IsHCParam lm → PI.UpqRep.IsDSHpk k r ε lm σ → ∀ (v : H) (ξ : Wp), v ∈ PI.UpqRep.smoothVecs (k := k) (r := r) σ →
    Integrable (Formalism.FourierDecayAlt.ThreeDimData.beInt D.z cStd D.π σ v v) (D.μW.prod D.μN) →
    ∫ x, I1 D σ v ξ x ∂(D.μW.prod D.μN) = star ⟪ξ, Formalism.FourierDecayAlt.ThreeDimData.be D.z cStd D.π σ D.μW D.μN v v ξ⟫_ℂ
def RightLimit : Prop :=
  ∀ (k r : ℕ) (Wp Wq : Type) [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [FiniteDimensional ℂ Wp]
    [NormedAddCommGroup Wq] [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wq] (D : RealPlaceData k r Wp Wq)
    (ε : Fin (2 * r + k + 1) → Bool) (lm : Fin (2 * r + k + 1) → ℝ)
    (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (σ : Mat k r → (H →L[ℂ] H)),
    IsHCParam lm → PI.UpqRep.IsDSHpk k r ε lm σ → ∀ (v' : H) (ξ' : Wq), v' ∈ PI.UpqRep.smoothVecs (k := k) (r := r) σ →
    Integrable (Formalism.FourierDecayAlt.ThreeDimData.beInt D.z' cStd D.π' σ v' v') (D.μW'.prod D.μN) →
    ∫ x, I2 D σ v' ξ' x ∂(D.μW'.prod D.μN) = ⟪ξ', Formalism.FourierDecayAlt.ThreeDimData.be D.z' cStd D.π' σ D.μW' D.μN v' v' ξ'⟫_ℂ
end PI.BICNZ


