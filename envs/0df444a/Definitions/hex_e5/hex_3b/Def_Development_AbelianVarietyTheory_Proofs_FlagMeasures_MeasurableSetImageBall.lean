-- Prove2me | Definitions.hex_e5.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MeasurableSetImageBall
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_MeasurableSetImageBall
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T07:04:40.445329+00:00
-- url     : https://prove2.me/theorems/e53bc973-6527-4f32-9c9a-49cc451e9e9f
-- title:
--   Measurable Set Image Ball
-- statement:
--   Definitions and structural lemmas for Measurable Set Image Ball, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/MeasurableSetImageBall.lean

import Mathlib
import Definitions.hex_7b.hex_88.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_NCoords
import Definitions.hex_83.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_BlockAnti
import Definitions.hex_f1.hex_29.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_MatGroupHaarUniqueFiniteCompactOpenPos
import Definitions.hex_62.hex_3f.Def_Formalism_PeriodIntegrals_QuotInv
import Definitions.hex_96.hex_4f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ChainRuleSmooth_ExpIntertwine
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Filter Topology Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgAlg GlobalTheory.SnMass
open scoped ENNReal
namespace GlobalTheory.GramExp
def GDef {N a : ℕ} (H : Matrix (Fin N) (Fin N) ℂ) (X : Fin N → Fin a → ℂ) : Prop :=
  ((Matrix.of X)ᴴ * H * Matrix.of X).det ≠ 0 ∧ PosOnPerp H (Matrix.of X)
def GGram {N : ℕ} (H : Matrix (Fin N) (Fin N) ℂ) (a : ℕ) : Set (HCo a) :=
  {t | ∃ X : Fin N → Fin a → ℂ, (Matrix.of X)ᴴ * H * Matrix.of X = hOf t ∧ GDef H X}
def GLaw {N : ℕ} (H : Matrix (Fin N) (Fin N) ℂ) (a : ℕ) (μ : Measure (Fin N → Fin N → ℂ)) (C : ℝ) : Prop :=
  0 < C ∧ ∀ Φ : (Fin N → Fin a → ℂ) → ℝ≥0∞, Measurable Φ → ∀ s : HCo a → Fin N → Fin a → ℂ,
    (∀ t ∈ GGram H a, (Matrix.of (s t))ᴴ * H * Matrix.of (s t) = hOf t) →
    (2 : ℝ≥0∞) ^ (N * a) * ∫⁻ X in {X | GDef H X}, Φ X =
      (2 : ℝ≥0∞) ^ (a * (a - 1) / 2) * ∫⁻ t in GGram H a,
        ENNReal.ofReal (C * ‖(hOf t).det‖ ^ (N - a)) *
          ∫⁻ g, Φ (Matrix.of.symm (Matrix.of g * Matrix.of (s t))) ∂μ
def Sgn {a : ℕ} (d : Fin a → ℂ) : Prop := ∀ i, d i = 1 ∨ d i = -1
def Dg {a : ℕ} (d : Fin a → ℂ) (m : ℕ) : Matrix (Fin (a + m)) (Fin (a + m)) ℂ :=
  Matrix.diagonal (Fin.append d fun _ : Fin m => (1 : ℂ))
def E0 (a m : ℕ) : Matrix (Fin (a + m)) (Fin a) ℂ := fun i j => if i = Fin.castAdd m j then 1 else 0
def embB (a : ℕ) {m : ℕ} (b : Matrix (Fin m) (Fin m) ℂ) : Matrix (Fin (a + m)) (Fin (a + m)) ℂ :=
  blockM 1 0 0 b
abbrev MP (a m : ℕ) : Type := (Fin m → Fin a → ℂ) × HCo a
def Ym {a : ℕ} (d : Fin a → ℂ) (m : ℕ) (y : MP a m) : Matrix (Fin (a + m)) (Fin (a + m)) ℂ :=
  Dg d m * (Complex.I • blockM (hOf y.2) (Matrix.of y.1)ᴴ (Matrix.of y.1) 0)
def xu {a : ℕ} (d : Fin a → ℂ) (u : HCo a) : Matrix (Fin a) (Fin a) ℂ :=
  1 + (1 / 2 : ℂ) • (Matrix.diagonal d * hOf u)
def tau {a : ℕ} (d : Fin a → ℂ) (u : HCo a) : HCo a := coOf ((xu d u)ᴴ * Matrix.diagonal d * xu d u)
def chi {a : ℕ} (d : Fin a → ℂ) (m : ℕ) (p : MP a m × HCo a) : Fin (a + m) → Fin a → ℂ :=
  Matrix.of.symm (NormedSpace.exp (Ym d m p.1) * E0 a m * xu d p.2)
def chiD {a : ℕ} (d : Fin a → ℂ) (m : ℕ) (p : MP a m × HCo a) : Fin (a + m) → Fin a → ℂ :=
  Matrix.of.symm (Ym d m p.1 * E0 a m + E0 a m * ((1 / 2 : ℂ) • (Matrix.diagonal d * hOf p.2)))
def tube {a : ℕ} (d : Fin a → ℂ) (m : ℕ) (ρ : ℝ) : Set (PI.MtM (a + m)) :=
  {g | ∃ y ∈ Metric.ball (0 : MP a m) ρ, Matrix.of g * E0 a m = NormedSpace.exp (Ym d m y) * E0 a m}
def psiB (m : ℕ) (v : HCo m) : Matrix (Fin m) (Fin m) ℂ := NormedSpace.exp (Complex.I • hOf v)
def phiG {a : ℕ} (d : Fin a → ℂ) (m : ℕ) (p : MP a m × HCo m) : Matrix (Fin (a + m)) (Fin (a + m)) ℂ :=
  NormedSpace.exp (Ym d m p.1) * embB a (psiB m p.2)
end GlobalTheory.GramExp


