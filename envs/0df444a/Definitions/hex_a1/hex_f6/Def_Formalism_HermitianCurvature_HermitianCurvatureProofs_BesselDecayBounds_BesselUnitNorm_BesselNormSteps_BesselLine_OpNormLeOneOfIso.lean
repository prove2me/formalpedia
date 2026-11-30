-- Prove2me | Definitions.hex_a1.hex_f6.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BesselDecayBounds_BesselUnitNorm_BesselNormSteps_BesselLine_OpNormLeOneOfIso
-- name    : Formalism_HermitianCurvature_HermitianCurvatureProofs_BesselDecayBounds_BesselUnitNorm_BesselNormSteps_BesselLine_OpNormLeOneOfIso
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T15:03:10.923231+00:00
-- url     : https://prove2.me/theorems/a1f6d12f-54e7-5dda-a11f-4832204b3097
-- title:
--   Op Norm Le One Of Iso
-- statement:
--   Definitions and structural lemmas for Op Norm Le One Of Iso, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/BesselDecayBounds/BesselUnitNorm/BesselNormSteps/BesselLine/OpNormLeOneOfIso.lean

import Definitions.hex_c9.hex_b4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BesselDecayBounds_BesselUnitNorm_BesselNormSteps_BesselLine_PartAIff
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Finset
open scoped InnerProductSpace
noncomputable section
namespace PI.WBL.Cv
open Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.S.ThB Formalism.BasicNotions PI.BesselLine PI.WBL
def GrpF (k r : ℕ) (z : Fin (2 * r + k + 1) → ℂ) : Prop :=
  (∀ a ∈ UH (Hpk k r), ∀ b ∈ UH (Hpk k r), a * b ∈ UH (Hpk k r)) ∧
  (∀ a ∈ UH (Hpk k r), a * a⁻¹ = 1 ∧ a⁻¹ * a = 1 ∧ a⁻¹ ∈ UH (Hpk k r)) ∧
  (∀ a ∈ UWset k r z, a⁻¹ ∈ UWset k r z) ∧ (∀ a ∈ Nset k r, a⁻¹ ∈ Nset k r) ∧
  (∀ h ∈ UWset k r z, ∀ n ∈ Nset k r, h⁻¹ * n * h ∈ Nset k r) ∧
  (∀ h ∈ UWset k r z, ∀ n ∈ Nset k r, h * n * h⁻¹ ∈ Nset k r) ∧
  (∀ a ∈ UWset k r z, ∀ b ∈ UWset k r z, a * b ∈ UWset k r z)
def SigU {k r : ℕ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (σ : Mx k r → (H →L[ℂ] H)) : Prop :=
  σ 1 = 1 ∧ (∀ a ∈ UH (Hpk k r), ∀ b ∈ UH (Hpk k r), σ (a * b) = (σ a).comp (σ b)) ∧
    ∀ a ∈ UH (Hpk k r), ∀ x : H, ‖σ a x‖ = ‖x‖
def PiU {k r : ℕ} {Wp : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp]
    (z : Fin (2 * r + k + 1) → ℂ) (π : Mx k r → (Wp →L[ℂ] Wp)) : Prop :=
  π 1 = 1 ∧ (∀ a ∈ UWset k r z, ∀ b ∈ UWset k r z, π (a * b) = (π a).comp (π b)) ∧
    ∀ a ∈ UWset k r z, ∀ x : Wp, ‖π a x‖ = ‖x‖
def PsiF (k r : ℕ) (z : Fin (2 * r + k + 1) → ℂ) (c : ℂ) : Prop :=
  (∀ n ∈ Nset k r, ∀ m ∈ Nset k r, psi k r z c (n * m) = psi k r z c n * psi k r z c m) ∧
  (∀ h ∈ UWset k r z, ∀ n ∈ Nset k r, psi k r z c (h⁻¹ * n * h) = psi k r z c n) ∧
  (∀ h ∈ UWset k r z, ∀ n ∈ Nset k r, psi k r z c (h * n * h⁻¹) = psi k r z c n) ∧
  (∀ n ∈ Nset k r, psi k r z c n⁻¹ = star (psi k r z c n))
def tEq {k r : ℕ} (h m : Mx k r) (p : Mt k r × Mt k r) : Mt k r × Mt k r :=
  (fun i j => (Matrix.of p.1 * h) i j, fun i j => (h⁻¹ * Matrix.of p.2 * h * m) i j)
def tInv {k r : ℕ} (p : Mt k r × Mt k r) : Mt k r × Mt k r :=
  (fun i j => (Matrix.of p.1)⁻¹ i j, fun i j => (Matrix.of p.1 * (Matrix.of p.2)⁻¹ * (Matrix.of p.1)⁻¹) i j)
def MeasF {k r : ℕ} {Wp : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp]
    (z : Fin (2 * r + k + 1) → ℂ) (π : Mx k r → (Wp →L[ℂ] Wp)) (μW μN : Measure (Mt k r)) : Prop :=
  (∀ᵐ p ∂(μW.prod μN), Matrix.of p.1 ∈ UWset k r z ∧ Matrix.of p.2 ∈ Nset k r) ∧
  (∀ h ∈ UWset k r z, ∀ m ∈ Nset k r, MeasurePreserving (tEq h m) (μW.prod μN) (μW.prod μN)) ∧
  MeasurePreserving tInv (μW.prod μN) (μW.prod μN) ∧
  AEStronglyMeasurable (fun x : Mt k r => π (Matrix.of x)⁻¹) μW
def DecayAt {k r : ℕ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (μW μN : Measure (Mt k r)) (σ : Mx k r → (H →L[ℂ] H)) : Prop :=
  ∀ v : H, IsKFinHpk (k := k) (r := r) σ v → ∃ (C : ℝ) (Ws : List (List (Mx k r))),
    (∀ W ∈ Ws, ∀ X ∈ W, InLieHpk k r X) ∧
    ∀ w ∈ smoothVecs (k := k) (r := r) σ,
      Integrable (fun p : Mt k r × Mt k r => ⟪v, σ (Matrix.of p.1 * Matrix.of p.2) w⟫_ℂ) (μW.prod μN) ∧
      ∫ p, ‖⟪v, σ (Matrix.of p.1 * Matrix.of p.2) w⟫_ℂ‖ ∂(μW.prod μN) ≤
        C * (Ws.map fun W => ‖dsigW σ W w‖).sum
section Lemmas
variable {k r : ℕ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {Wp : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [CompleteSpace Wp]
end Lemmas
end PI.WBL.Cv


