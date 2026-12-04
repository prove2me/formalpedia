-- Prove2me | Definitions.hex_c7.hex_78.Def_Development_WeilBound_ThetaLifts_LocalTheory_SplitInv2
-- name    : Development_WeilBound_ThetaLifts_LocalTheory_SplitInv2
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-03T21:00:42.192328+00:00
-- url     : https://prove2.me/theorems/c7782900-d651-59f2-a56a-086b68edede9
-- title:
--   Split Inv2
-- statement:
--   Definitions and structural lemmas for Split Inv2, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LocalTheory/SplitInv2.lean

import Definitions.hex_57.hex_60.Def_Development_WeilBound_ThetaLifts_LocalTheory_UnramifiedDeterminedBySpherical
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace PositivityTheory.ThKG.Loc
open scoped TensorProduct NNReal Matrix nonZeroDivisors
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
def SplitInv2 : Prop :=
  ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E) (a a' : ℕ) (G : Geo σ a a') (X : Chars F E) (om : Rep σ G.V G.W) (om' : Rep σ G.V' G.W), IsTriple B G X om om' →
    ∀ (d₁ : ℕ) (W₁ : Spc F E d₁) (H' : Plane E (a + a') d₁) (i₀ i₁ : ℕ), H'.IsAdapted σ B G.W W₁ i₀ i₁ →
    ∀ f, ((∃ Φ ∈ PolData B G.M, f = G.M.I om Φ) ∨
      ∃ Φ' ∈ PolData B G.M', (Φ' ∈ G.M'.So B.ψ B.τ₁ ∨ G.q = 0) ∧ f = G.M'.I om' Φ') →
    ∀ fa fb, Split2 W₁ H' X f fa fb → (∀ u ∈ unip σ G.W H', ∀ h, fa (u * h) = fa h ∧ fb (u * h) = fb h) ∧
      (f = 0 → fa = 0 ∧ fb = 0)
end PositivityTheory.ThKG.Loc
end


