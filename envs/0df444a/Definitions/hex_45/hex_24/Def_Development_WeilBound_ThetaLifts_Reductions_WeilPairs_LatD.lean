-- Prove2me | Definitions.hex_45.hex_24.Def_Development_WeilBound_ThetaLifts_Reductions_WeilPairs_LatD
-- name    : Development_WeilBound_ThetaLifts_Reductions_WeilPairs_LatD
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-04T02:20:44.894852+00:00
-- url     : https://prove2.me/theorems/4524b8d0-1aec-5b9d-b1ed-d68311d438d3
-- title:
--   Lat D
-- statement:
--   Definitions and structural lemmas for Lat D, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/Reductions/WeilPairs/LatD.lean

import Definitions.hex_05.hex_20.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeilTensorModels
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace PositivityTheory.ThKW
open NumberField GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open scoped Matrix
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
def LatO (σ : E →ₐ[F] E) {n : ℕ} (J : Matrix (Fin n) (Fin n) E) : Prop :=
  ∃ L : Submodule (𝓞 E) (Fin n → E), L.IsLattice E ∧ ∀ y, y ∈ L ↔ ∀ x ∈ L, IsIntegral ℤ (form σ J y x)
def LatD (σ : E →ₐ[F] E) {n : ℕ} (J : Matrix (Fin n) (Fin n) E) : Prop :=
  ∃ L : Submodule (𝓞 E) (Fin n → E), L.IsLattice E ∧
    ∀ y, y ∈ L ↔ ∀ x ∈ L, ∀ o : 𝓞 E, IsIntegral ℤ (Algebra.trace ℚ E (o * form σ J y x))
def Lat (σ : E →ₐ[F] E) {nS nT : ℕ} (JS : Matrix (Fin nS) (Fin nS) E) (JT : Matrix (Fin nT) (Fin nT) E) (ξ₀ : E) : Prop :=
  LatO σ JTᵀ ∧ LatD σ (-(ξ₀ • JS⁻¹))
end PositivityTheory.ThKW
end


