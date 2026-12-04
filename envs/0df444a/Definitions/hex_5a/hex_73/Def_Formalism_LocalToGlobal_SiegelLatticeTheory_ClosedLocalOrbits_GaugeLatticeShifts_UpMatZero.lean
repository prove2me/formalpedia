-- Prove2me | Definitions.hex_5a.hex_73.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_UpMatZero
-- name    : Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_UpMatZero
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-03T16:36:09.068907+00:00
-- url     : https://prove2.me/theorems/5a730919-48e1-55f2-bce3-b02cec546c67
-- title:
--   Up Mat Zero
-- statement:
--   Definitions and structural lemmas for Up Mat Zero, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/UpMatZero.lean

import Mathlib
import Definitions.hex_5c.hex_3d.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_DetUpMatSub
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S
open scoped ENNReal ComplexConjugate
open Matrix
namespace Formalism.L2.SG.RealObj.InfCut.JacobianCoordinates.JL
open Formalism.L2.SG.RealObj Formalism.L2.SG.HidaSetting
def mulU {r : ℕ} (a b : UC r) : UC r := fun p => (upMat a * upMat b) p.1.1 p.1.2
structure IsClSub {n : ℕ} {ε : Fin n → Bool} (H : Set (Formalism.REAL.UJ ε)) : Prop where
  one_mem : (1 : Formalism.REAL.UJ ε) ∈ H
  mul_mem : ∀ x ∈ H, ∀ y ∈ H, x * y ∈ H
  inv_mem : ∀ x ∈ H, x⁻¹ ∈ H
  closed : IsClosed H
def SSHaar : Prop :=
  ∀ (n : ℕ) (ε : Fin n → Bool) (H : Set (Formalism.REAL.UJ ε)), IsClSub H →
    (∃ μ, IsHaarS H μ) ∧
    ∀ μ m : Measure (Formalism.REAL.UJ ε), IsHaarS H μ → m Hᶜ = 0 → (∀ s ∈ H, m.map (fun x => s * x) = m) →
      IsFiniteMeasureOnCompacts m → ∃ c : ℝ≥0∞, c ≠ ∞ ∧ m = c • μ
def SSGrp : Prop :=
  ∀ (n r k : ℕ) (ε : Fin n → Bool) (e : Fin r → Fin n → ℂ) (z z' : Fin n → ℂ) (T T' : ℝ),
    FrameLoc ε k e z z' T T' → IsClSub (SLoc ε e z) ∧ IsClSub (GradedDegreeZeroIsLocal ε e z)
def SSSec : Prop :=
  ∀ (n r k : ℕ) (ε : Fin n → Bool) (e : Fin r → Fin n → ℂ) (z z' : Fin n → ℂ) (T T' sc : ℝ),
    FrameLoc ε k e z z' T T' → 0 < sc →
    ∃ σ : UC r → Formalism.REAL.UJ ε, Continuous σ ∧ (∀ y, σ y ∈ SLoc ε e z) ∧
      ∀ y b, uMat (σ y)⁻¹ *ᵥ famSc sc e z b = ∑ a, upMat y a b • famSc sc e z a
def SSCoord : Prop :=
  ∀ (n r k : ℕ) (ε : Fin n → Bool) (e : Fin r → Fin n → ℂ) (z z' : Fin n → ℂ) (T T' sc : ℝ),
    FrameLoc ε k e z z' T T' → 0 < sc →
    ∃ π : Formalism.REAL.UJ ε → UC r, Continuous π ∧
      (∀ g ∈ SLoc ε e z, ∀ y : UC r,
        (∀ b, uMat g⁻¹ *ᵥ famSc sc e z b = ∑ a, upMat y a b • famSc sc e z a) → π g = y) ∧
      (∀ g ∈ SLoc ε e z, ∀ h ∈ SLoc ε e z, π (g * h) = mulU (π h) (π g)) ∧
      (∀ g ∈ SLoc ε e z, ∀ h ∈ SLoc ε e z, π g = π h → g * h⁻¹ ∈ GradedDegreeZeroIsLocal ε e z) ∧
      (∀ g ∈ GradedDegreeZeroIsLocal ε e z, g ∈ SLoc ε e z ∧ π g = 0)
def SSBiInv0 : Prop :=
  ∀ (n r k : ℕ) (ε : Fin n → Bool) (e : Fin r → Fin n → ℂ) (z z' : Fin n → ℂ) (T T' : ℝ),
    FrameLoc ε k e z z' T T' →
    ∀ μ0 : Measure (Formalism.REAL.UJ ε), IsHaarS (GradedDegreeZeroIsLocal ε e z) μ0 →
    ∀ t ∈ SLoc ε e z, ∀ u ∈ SLoc ε e z, t * u ∈ GradedDegreeZeroIsLocal ε e z → μ0.map (fun x => t * x * u) = μ0
def SSLebU : Prop :=
  ∀ (r : ℕ) (b : UC r), MeasurePreserving (fun a : UC r => mulU a b) volume volume
end Formalism.L2.SG.RealObj.InfCut.JacobianCoordinates.JL


