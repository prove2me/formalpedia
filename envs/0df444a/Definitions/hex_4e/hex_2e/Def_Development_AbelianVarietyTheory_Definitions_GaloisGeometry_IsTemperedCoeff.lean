-- Prove2me | Definitions.hex_4e.hex_2e.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsTemperedCoeff
-- name    : Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsTemperedCoeff
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-29T04:46:32.61856+00:00
-- url     : https://prove2.me/theorems/4e2e48ba-7c73-5192-b613-d8fd20a5bc4e
-- title:
--   Is Tempered Coeff
-- statement:
--   Definitions and structural lemmas for Is Tempered Coeff, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GaloisGeometry/IsTemperedCoeff.lean

import Mathlib
import Definitions.hex_76.hex_19.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NonemptyEquivMultiProdOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory GlobalTheory.PRep GlobalTheory.SmGL
namespace GlobalTheory.LocGL
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  {V : Type} [AddCommGroup V] [Module ℂ V] {N : ℕ}
variable (k N) in

abbrev AdGL : Type := GL (Fin N) k ⧸ Subgroup.center (GL (Fin N) k)
def CoeffLp (p : ℝ) (π : Representation ℂ (GL (Fin N) k) V) : Prop :=
  ∀ [MeasurableSpace (AdGL k N)] [BorelSpace (AdGL k N)] (μ : Measure (AdGL k N)), μ.IsHaarMeasure →
    ∀ (v : V) (l : Module.Dual ℂ V), IsOpen {g : GL (Fin N) k | l ∘ₗ π g = l} →
      ∃ F : AdGL k N → ℝ, (∀ g : GL (Fin N) k, F (QuotientGroup.mk g) = ‖l (π g v)‖) ∧ MemLp F (ENNReal.ofReal p) μ
def IsSqIntCoeff (π : Representation ℂ (GL (Fin N) k) V) : Prop := CoeffLp 2 π
def IsTemperedCoeff (π : Representation ℂ (GL (Fin N) k) V) : Prop := ∀ ε : ℝ, 0 < ε → CoeffLp (2 + ε) π
end GlobalTheory.LocGL


