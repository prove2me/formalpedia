-- Prove2me | Definitions.hex_7a.hex_b4.Def_Development_WeilBound_ThetaLifts_LatticeBasics_OffOpenAlt
-- name    : Development_WeilBound_ThetaLifts_LatticeBasics_OffOpenAlt
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-03T13:57:33.626091+00:00
-- url     : https://prove2.me/theorems/7ab44d34-aea6-5030-8c4a-2ed3f69da276
-- title:
--   Off Open Alt
-- statement:
--   Definitions and structural lemmas for Off Open Alt, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LatticeBasics/OffOpenAlt.lean

import Definitions.hex_c2.hex_bf.Def_Development_WeilBound_ThetaLifts_LatticeBasics_PairsStable
import Definitions.hex_64.hex_4b.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_PlaneRemovalConfiguration
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.ThK.Dbl
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
def OffOpen : Prop :=
  ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E) (n : ℕ) (Y : Spc F E n) r s, B.IsGood σ → Y.IsSkew σ B r s →
    ∀ e : UA σ Y.J × UA σ Y.J →* G2 σ Y, (∀ h h', IsEmb h h' (e (h, h'))) → ∀ γ ∈ rat2 σ Y,
      (¬ ∃ δ ∈ ratU σ Y.J, γ * (e (1, δ))⁻¹ ∈ par2 σ Y) →
      ∃ U : Submodule E (Fin n → E), U ≠ ⊥ ∧ (∀ u ∈ U, ∀ u' ∈ U, form σ Y.J u u' = 0) ∧
        (∀ m ∈ PositivityTheory.ThKEnd.unipU σ Y U, ∃ t, IsPar (γ * e (1, m) * γ⁻¹) t ∧ Matrix.GeneralLinearGroup.det t = 1 ∧
          Matrix.GeneralLinearGroup.det m.1 = 1) ∧
        ∀ δ ∈ ratU σ Y.J, γ * e (1, δ) * γ⁻¹ ∈ par2 σ Y → ∀ m ∈ PositivityTheory.ThKEnd.unipU σ Y U, δ * m * δ⁻¹ ∈ PositivityTheory.ThKEnd.unipU σ Y U
def HtEmb : Prop :=
  ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (n : ℕ) (Y : Spc F E n),
    ∃ C : ℝ≥0, (∀ h h' x, IsEmb (σ := σ) (Y := Y) h h' x → ht2 x ≤ C * (ht h * ht h')) ∧
      (∀ h h' : UA σ Y.J, ht (h * h') ≤ C * (ht h * ht h')) ∧ ∀ h : UA σ Y.J, 1 ≤ ht h
end GlobalTheory.ThK.Dbl
end


