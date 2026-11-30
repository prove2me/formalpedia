-- Prove2me | Definitions.hex_5a.hex_a4.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_VolumePerpendicular
-- name    : Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_VolumePerpendicular
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T11:04:24.791055+00:00
-- url     : https://prove2.me/theorems/5aa415d5-667b-45f2-b5c8-71d4fb8fe79b
-- title:
--   Volume Perpendicular
-- statement:
--   Definitions and structural lemmas for Volume Perpendicular, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/TorsionBlocks/VolumePerpendicular.lean

import Mathlib
import Definitions.hex_15.hex_c4.Def_Formalism_SharpRestriction_GlobalSchurBounds_StandardLattice
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.IndefiniteRowSideFullHecke.VolumePerpendicular
open NumberField MeasureTheory Formalism.BasicNotions Formalism.MainNotions.StandardLattice Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
section Spaces
variable {E : Type} [Field E] [NumberField E] [StarRing E]
def IsKind (W : HSpace E) (M P Q : ℕ) : Prop :=
  W.rank = M ∧ W.SigOK ∧ ∀ τ : E →+* ℂ, W.sig τ = (P, Q)
def IsPerp (W : HSpace E) (x : W.V) (W' : HSpace E) (ι : W'.V →ₗ[E] W.V) : Prop :=
  Function.Injective ι ∧ (∀ a b, W.hD (ι a) (ι b) = W'.hD a b) ∧
    ∀ y : W.V, (∃ a, ι a = y) ↔ W.hD y x = 0
end Spaces
def IsVol (D : D7) : letI := D.host.cmStar; HSpace D.host.E → ℕ → ℕ → ℝ → Prop :=
  letI := D.host.cmStar
  fun W P Q V =>
    0 < V ∧
    AllSome (IsVolMeas D W P Q) fun μ =>
    AllSome (fun 𝓕 => IsFundamentalDomain (HFinIn (AF D.host.F) D.sp.cm.sig W.gram) 𝓕 μ) fun 𝓕 =>
      μ 𝓕 = ENNReal.ofReal V
def Concl (D : D7) : letI := D.host.cmStar;
    HSpace D.host.E → ℕ → ℕ → ℕ → D.host.E → ℕ → ℕ → Prop :=
  letI := D.host.cmStar
  fun W M P Q β P' Q' =>
    (∃ x : W.V, W.hD x x = β) ∧
    ∀ x : W.V, W.hD x x = β →
      (∃ (W' : HSpace D.host.E) (ι : W'.V →ₗ[D.host.E] W.V),
        IsPerp W x W' ι ∧ IsKind W' (M - 1) P' Q') ∧
      ∀ (W' : HSpace D.host.E) (ι : W'.V →ₗ[D.host.E] W.V), IsPerp W x W' ι → W'.SigOK →
        IsKind W' (M - 1) P' Q' ∧
        ∃ V V' : ℝ, IsVol D W P Q V ∧ IsVol D W' P' Q' V' ∧
          V / V' = Formalism.HermitianLatticesTheory.massRatioRightSide D.host.E M
def VolumeRatio (D : D7) : Prop :=
  letI := D.host.cmStar
  ∀ (W : HSpace D.host.E) (M P Q : ℕ), IsKind W M P Q → 3 ≤ M →
    (1 ≤ P → Concl D W M P Q 1 (P - 1) Q) ∧ (1 ≤ Q → Concl D W M P Q (-1) P (Q - 1))
end GlobalTheory.IndefiniteRowSideFullHecke.VolumePerpendicular


