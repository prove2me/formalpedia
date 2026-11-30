-- Prove2me | Definitions.hex_d0.hex_89.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_BesselExistenceUniformOfFacts
-- name    : Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_BesselExistenceUniformOfFacts
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T05:38:52.574056+00:00
-- url     : https://prove2.me/theorems/d089f60a-21cc-4347-9f71-7bd8a26f0f9b
-- title:
--   Bessel Existence Uniform Of Facts
-- statement:
--   Definitions and structural lemmas for Bessel Existence Uniform Of Facts, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/UnimodularSchurMeasures/BesselExistenceUniformOfFacts.lean

import Definitions.hex_5e.hex_3c.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleySignature
import Definitions.hex_e1.hex_d7.Def_Formalism_FlagUnipotentLattices_ThirdHeightFromSecond
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.MainNotions.LeviCoordinates
open MeasureTheory Matrix Finset
open scoped InnerProductSpace ENNReal
open Formalism.MainNotions.S Formalism.MainNotions.CayleySignature
section Grp
variable {k r : ℕ}
end Grp
structure BData : Type 1 where
  k : ℕ
  r : ℕ
  z : Fin (2 * r + k + 1) → ℂ
  c : Fin r → ℂ
  u : Fin k → ℝ
  v : Fin (k - 1) → ℝ
  b : Fin (2 * r + 2) → ℝ
  H : Type
  [hN : NormedAddCommGroup H]
  [hI : InnerProductSpace ℂ H]
  [hC : CompleteSpace H]
  σ : Mat k r → (H →L[ℂ] H)
  Vp : Type
  [vN : NormedAddCommGroup Vp]
  [vI : InnerProductSpace ℂ Vp]
  [vF : FiniteDimensional ℂ Vp]
  π : Mat k r → (Vp →L[ℂ] Vp)
  w : H
  μG : Measure (Formalism.QuantumDeterminants.Mt k r)
  μS : Measure (Formalism.QuantumDeterminants.Mt k r)
  ν : Measure (Formalism.QuantumDeterminants.Mt k r)
attribute [instance] BData.hN BData.hI BData.hC BData.vN BData.vI BData.vF
namespace BData
variable (X : BData)
abbrev G : Set (Mat X.k X.r) := Formalism.QuantumDeterminants.UH (Formalism.QuantumDeterminants.Hpk X.k X.r)
abbrev ψ : Mat X.k X.r → ℂ := psiGen X.k X.r X.z X.c
abbrev e : Mat X.k X.r → ℂ := eFun X.μG X.σ X.w
def Hyp : Prop :=
  RealPlaceNumericalSetting X.k X.r X.z X.c X.u X.v X.b ∧ IsDSHpk X.k X.r (eps48 X.k X.r) (lam48 X.k X.r X.v X.b) X.σ ∧
    IsHCTypeW X.k X.r X.z X.u X.π ∧ IsLowUnitH X.k X.r (eps48 X.k X.r) (lam48 X.k X.r X.v X.b) X.σ X.w ∧
    IsHaarOn X.G X.μG ∧ IsHaarOn (Formalism.QuantumDeterminants.Sset X.k X.r X.z) X.μS ∧ IsQuotMeas X.μG X.μS X.ν
def IsSol (W : Mat X.k X.r → X.Vp) : Prop :=
  AEStronglyMeasurable (fun x => W (Matrix.of x)) X.μG ∧ AEStronglyMeasurable (fun x => W (Matrix.of x)) X.ν ∧
    IsSPsiEquiv X.z X.ψ X.π W ∧ l2SG X.ν W < ⊤ ∧ l2SG X.ν W ≠ 0 ∧
    ∀ x ∈ X.G, rconv X.μG X.e W x = W x
def IsFun (B : X.H → X.Vp) : Prop :=
  IsBesselMapSm X.z X.ψ X.σ X.π B ∧ HasOrdLe X.k X.r (rk48 X.k X.r ^ 2 / 2 + 1) X.σ B ∧
    ∃ x ∈ smoothVecs (k := X.k) (r := X.r) X.σ, B x ≠ 0
def W' (B : X.H → X.Vp) : Mat X.k X.r → X.Vp := fun g => B (X.σ g X.w)
def Φ (B : X.H → X.Vp) (χ : Mat X.k X.r → ℝ) : Mat X.k X.r → X.Vp := fun g => (χ g : ℂ) • X.W' B g
def Wf (B : X.H → X.Vp) (χ : Mat X.k X.r → ℝ) : Mat X.k X.r → X.Vp := rconv X.μG X.e (X.Φ B χ)
def OrbitSmooth : Prop := ∀ g ∈ X.G, X.σ g X.w ∈ smoothVecs (k := X.k) (r := X.r) X.σ
def OrbitNZ (B : X.H → X.Vp) : Prop := ∃ g ∈ X.G, B (X.σ g X.w) ≠ 0
def IsCut (B : X.H → X.Vp) (χ : Mat X.k X.r → ℝ) : Prop :=
  (∀ g, 0 ≤ χ g) ∧ (∀ s ∈ Formalism.QuantumDeterminants.Sset X.k X.r X.z, ∀ g ∈ X.G, χ (s * g) = χ g) ∧
    AEStronglyMeasurable (fun x => X.Φ B χ (Matrix.of x)) X.μG ∧ (∃ M : ℝ, ∀ g ∈ X.G, ‖X.Φ B χ g‖ ≤ M) ∧
    ((∫⁻ x, (‖X.Φ B χ (Matrix.of x)‖₊ : ℝ≥0∞) ^ 2 ∂X.ν) < ⊤ ∧
      ∃ Ω : Set (Mat X.k X.r), IsCompact Ω ∧
        ∀ g ∈ X.G, χ g ≠ 0 → ∃ s ∈ Formalism.QuantumDeterminants.Sset X.k X.r X.z, s * g ∈ Ω) ∧
    0 < ∫ x, χ (Matrix.of x) * ‖X.W' B (Matrix.of x)‖ ^ 2 ∂X.ν
def CutStep (B : X.H → X.Vp) : Prop := X.OrbitNZ B → ∃ χ, X.IsCut B χ
def ConvolutionKernelIntegrable : Prop := Integrable (fun x => X.e (Matrix.of x)) X.μG
def IdemStep (B : X.H → X.Vp) : Prop :=
  ∀ χ, X.IsCut B χ → ∀ x ∈ X.G, rconv X.μG X.e (X.Wf B χ) x = X.Wf B χ x
def ProjectionSquareIntegrable (B : X.H → X.Vp) : Prop :=
  ∀ χ, X.IsCut B χ → AEStronglyMeasurable (fun x => X.Wf B χ (Matrix.of x)) X.μG ∧
    AEStronglyMeasurable (fun x => X.Wf B χ (Matrix.of x)) X.ν ∧ l2SG X.ν (X.Wf B χ) < ⊤
def Pairing (B : X.H → X.Vp) : Prop :=
  ∀ χ, X.IsCut B χ →
    ∫ x, ⟪X.W' B (Matrix.of x), X.Wf B χ (Matrix.of x)⟫_ℂ ∂X.ν =
      ∫ x, ⟪X.W' B (Matrix.of x), (χ (Matrix.of x) : ℂ) • X.W' B (Matrix.of x)⟫_ℂ ∂X.ν
variable {X}
end BData
def BesselExistenceFacts : Prop :=
  ∀ X : BData, X.Hyp → ∀ B : X.H → X.Vp, X.IsFun B →
    X.OrbitSmooth ∧ X.OrbitNZ B ∧ X.CutStep B ∧ X.ConvolutionKernelIntegrable ∧ X.IdemStep B ∧ X.ProjectionSquareIntegrable B ∧ X.Pairing B
end Formalism.MainNotions.LeviCoordinates
end


