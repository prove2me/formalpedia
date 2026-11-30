-- Prove2me | Definitions.hex_e0.hex_92.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SesquilinearRowSplitting_CoreStepOf
-- name    : Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SesquilinearRowSplitting_CoreStepOf
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-28T13:45:48.355886+00:00
-- url     : https://prove2.me/theorems/e0921a05-0fd6-51fc-853d-30a0a00ab512
-- title:
--   Core Step Of
-- statement:
--   Definitions and structural lemmas for Core Step Of, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/SesquilinearRowSplitting/CoreStepOf.lean

import Mathlib
import Definitions.hex_e0.hex_fd.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SesquilinearRowSplitting_CoreStep
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat
namespace PI.SRW
def FrameP {E : Type} [Field E] [NumberField E] [StarRing E] (S : HSpace E) {r : ℕ} {T : E}
    (aa : Fin r → FractionalIdeal (nonZeroDivisors (𝓞 E)) E) (F0 : FlagG S r T)
    (Λ : Submodule (𝓞 E) S.V) (f : Fin r → S.V) : Prop :=
  (∀ a b, S.hT (F0.e a) (f b) = if a = b then 1 else 0) ∧ (∀ b, S.hT (f b) F0.z = 0) ∧
    (∀ b, ∀ x ∈ Λ, S.hT (f b) x ∈ aa b)
def FrameStep : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] [StarRing E] (S : HSpace E) (r : ℕ) (T : E)
    (aa : Fin r → FractionalIdeal (nonZeroDivisors (𝓞 E)) E) (F0 : FlagG S r T)
    (Λ : Submodule (𝓞 E) S.V), CoreHyp S aa F0 Λ → ∃ f, FrameP S aa F0 Λ f
def DualEStep : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] [StarRing E] (S : HSpace E) (r : ℕ) (T : E)
    (aa : Fin r → FractionalIdeal (nonZeroDivisors (𝓞 E)) E) (F0 : FlagG S r T)
    (Λ : Submodule (𝓞 E) S.V), CoreHyp S aa F0 Λ → ∀ b, ∀ x ∈ Λ, S.hT (F0.e b) x ∈ (aa b)⁻¹
def DualFStep : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] [StarRing E] (S : HSpace E) (r : ℕ) (T : E)
    (aa : Fin r → FractionalIdeal (nonZeroDivisors (𝓞 E)) E) (F0 : FlagG S r T)
    (Λ : Submodule (𝓞 E) S.V), CoreHyp S aa F0 Λ → ∀ f, FrameP S aa F0 Λ f →
      ∀ b, ∀ y ∈ (aa b)⁻¹, y • f b ∈ Λ
def IsoStep : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] [StarRing E] (S : HSpace E) (r : ℕ) (T : E)
    (aa : Fin r → FractionalIdeal (nonZeroDivisors (𝓞 E)) E) (F0 : FlagG S r T)
    (Λ : Submodule (𝓞 E) S.V), CoreHyp S aa F0 Λ → ∀ f, FrameP S aa F0 Λ f →
      ∃ f', FrameP S aa F0 Λ f' ∧ ∀ a b, S.hT (f' a) (f' b) = 0
def AsmStep : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] [StarRing E] (S : HSpace E) (r : ℕ) (T : E)
    (aa : Fin r → FractionalIdeal (nonZeroDivisors (𝓞 E)) E) (F0 : FlagG S r T)
    (Λ : Submodule (𝓞 E) S.V), CoreHyp S aa F0 Λ → ∀ f, FrameP S aa F0 Λ f →
      (∀ a b, S.hT (f a) (f b) = 0) → Formalism.L2.SG.Saturated.IsSplitBy aa F0 Λ
end PI.SRW


