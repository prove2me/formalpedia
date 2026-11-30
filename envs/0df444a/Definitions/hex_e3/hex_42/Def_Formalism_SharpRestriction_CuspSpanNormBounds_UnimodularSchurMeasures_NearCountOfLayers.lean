-- Prove2me | Definitions.hex_e3.hex_42.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_NearCountOfLayers
-- name    : Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_NearCountOfLayers
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-28T12:00:25.211056+00:00
-- url     : https://prove2.me/theorems/e342d664-b9b5-5394-b0af-892f25c3d232
-- title:
--   Near Count Of Layers
-- statement:
--   Definitions and structural lemmas for Near Count Of Layers, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/UnimodularSchurMeasures/NearCountOfLayers.lean

import Definitions.hex_c0.hex_de.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_CnMeasurablePsi
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.MainNotions.LeviCoordinates
open MeasureTheory NumberField Matrix Finset
open scoped InnerProductSpace ComplexOrder ENNReal
open Formalism.MainNotions.S Formalism.MainNotions.PlaceDegreeData Formalism.MainNotions.BridgeLemma
def cn_isNear (X : CData) (εN : ℝ) (x : X.I.GA) (γ : X.I.GFset) : Prop :=
  (γ ≠ X.one' ∧ ∀ v, X.dist x γ v ≤ εN) ∧ X.φ (x⁻¹ * (γ : X.I.GA) * x) ≠ 0
def CSize.NearLayers {X : CData} (S : CSize X) (εN δ : ℝ) : Prop :=
  (∀ x ∈ S.I0, ∀ γ : X.I.GFset, γ ≠ X.one' → (∀ v, X.dist x γ v ≤ εN) → X.φ (x⁻¹ * (γ : X.I.GA) * x) = 0) ∧
    ∀ (J : ℕ) (c : Composition J), ∀ x ∈ S.str J c, S.tau J c x ∈ cn_Reg c.length ∧
      ∃ (e : Fin (Fintype.card (cn_Root c.length)) ≃ cn_Root c.length) (β : ℕ → Type) (π : ∀ i, X.I.GFset → β i),
        (∀ γ γ', cn_isNear X εN x γ → cn_isNear X εN x γ' → π 0 γ = π 0 γ') ∧
        (∀ γ γ', cn_isNear X εN x γ → cn_isNear X εN x γ' →
          π (Fintype.card (cn_Root c.length)) γ = π (Fintype.card (cn_Root c.length)) γ' → γ = γ') ∧
        ∀ (i : Fin (Fintype.card (cn_Root c.length))) (T : Finset X.I.GFset), (∀ γ ∈ T, cn_isNear X εN x γ) →
          (∀ y ∈ T, ∀ z ∈ T, π i y = π i z) → (∀ y ∈ T, ∀ z ∈ T, π (i + 1) y = π (i + 1) z → y = z) →
          ∃ laM : ℝ, cn_la (S.tau J c x) (e i) / 2 ≤ laM ∧
            (T.card : ℝ) ≤ (1 + 2 * (∏ _v : InfinitePlace X.I.F, 3 * δ) ^ (1 / (Fintype.card (InfinitePlace X.I.F) : ℝ)) / laM) ^
              (cn_dim c.blocksFun (X.I.n - 2 * J) (e i) * Fintype.card (InfinitePlace X.I.F))
end Formalism.MainNotions.LeviCoordinates
end


