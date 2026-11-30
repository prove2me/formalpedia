-- Prove2me | Definitions.hex_42.hex_24.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_BesselLevi
-- name    : Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_BesselLevi
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-28T07:53:43.457659+00:00
-- url     : https://prove2.me/theorems/422450b7-a7ef-48c0-829e-00f9ea4985b8
-- title:
--   Bessel Levi
-- statement:
--   Definitions and structural lemmas for Bessel Levi, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/HaarTransversals/UnitaryHaarProducts/BesselLevi.lean

import Mathlib
import Definitions.hex_70.hex_95.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_BesselFrame
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Formalism.L2.SG.HidaSetting Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.CayleySignature
open scoped InnerProductSpace
set_option linter.unusedSimpArgs false
namespace Formalism.L2.SG.Pf.WFL
variable {k r : ℕ}
section Rev
variable {ε : Fin (2 * r + k + 1) → Bool} {e f : Fin r → Fin (2 * r + k + 1) → ℂ}
  {wf : Fin k → Fin (2 * r + k + 1) → ℂ} {z0 : Fin (2 * r + k + 1) → ℂ}
end Rev
section Levi
variable {ε : Fin (2 * r + k + 1) → Bool} {e f : Fin r → Fin (2 * r + k + 1) → ℂ}
  {wf : Fin k → Fin (2 * r + k + 1) → ℂ} {z0 : Fin (2 * r + k + 1) → ℂ}
end Levi
def LocHNProps : Prop :=
  ∀ (k r : ℕ) (ε : Fin (2 * r + k + 1) → Bool) (e f : Fin r → Fin (2 * r + k + 1) → ℂ)
    (wf : Fin k → Fin (2 * r + k + 1) → ℂ) (z0 z : Fin (2 * r + k + 1) → ℂ) (c : ℂ),
    IsFrameJ ε e f wf z0 → c ≠ 0 → z0 = c • z →
    IsClosed {g : Formalism.REAL.UJ ε | InN ε e z (uMat g)} ∧
    IsCompact {g : Formalism.REAL.UJ ε | (∀ a, uMat g *ᵥ e a = e a) ∧ (∀ a, uMat g *ᵥ f a = f a) ∧ uMat g *ᵥ z = z} ∧
    ((1 : Formalism.REAL.UJ ε) ∈ {g : Formalism.REAL.UJ ε | InN ε e z (uMat g)} ∧
      (∀ a ∈ {g : Formalism.REAL.UJ ε | InN ε e z (uMat g)}, ∀ b ∈ {g : Formalism.REAL.UJ ε | InN ε e z (uMat g)},
        a * b ∈ {g : Formalism.REAL.UJ ε | InN ε e z (uMat g)}) ∧
      ∀ a ∈ {g : Formalism.REAL.UJ ε | InN ε e z (uMat g)}, a⁻¹ ∈ {g : Formalism.REAL.UJ ε | InN ε e z (uMat g)}) ∧
    (∀ h : Formalism.REAL.UJ ε, ((∀ a, uMat h *ᵥ e a = e a) ∧ (∀ a, uMat h *ᵥ f a = f a) ∧ uMat h *ᵥ z = z) →
      ∀ m : Formalism.REAL.UJ ε, InN ε e z (uMat m) → InN ε e z (uMat (h * m * h⁻¹)))
def NUnimodLoc : Prop :=
  ∀ (k r : ℕ) (ε : Fin (2 * r + k + 1) → Bool) (e f : Fin r → Fin (2 * r + k + 1) → ℂ)
    (wf : Fin k → Fin (2 * r + k + 1) → ℂ) (z0 z : Fin (2 * r + k + 1) → ℂ) (c : ℂ),
    IsFrameJ ε e f wf z0 → c ≠ 0 → z0 = c • z →
    ∀ μ : Measure (Formalism.REAL.UJ ε), SigmaFinite μ → μ ≠ 0 → μ {g : Formalism.REAL.UJ ε | InN ε e z (uMat g)}ᶜ = 0 →
      (∀ s ∈ {g : Formalism.REAL.UJ ε | InN ε e z (uMat g)}, μ.map (fun x => s * x) = μ) →
      ∀ s ∈ {g : Formalism.REAL.UJ ε | InN ε e z (uMat g)}, μ.map (fun x => x * s) = μ
end Formalism.L2.SG.Pf.WFL


