-- Prove2me | Definitions.hex_87.hex_77.Def_Development_WeilBound_ThetaLifts_LocalTheory_DixmierCommutants_KilEmpty
-- name    : Development_WeilBound_ThetaLifts_LocalTheory_DixmierCommutants_KilEmpty
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T17:24:45.925485+00:00
-- url     : https://prove2.me/theorems/8777c334-c5bc-53dd-9a13-3731d359ff4d
-- title:
--   Kil Empty
-- statement:
--   Definitions and structural lemmas for Kil Empty, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LocalTheory/DixmierCommutants/KilEmpty.lean

import Definitions.hex_b4.hex_94.Def_Development_WeilBound_ThetaLifts_LocalTheory_DixmierCommutants_ExistsInvar
import Definitions.hex_a2.hex_88.Def_Development_WeilBound_ThetaLifts_LocalTheory_DixmierCommutants_SlopeTestRemainingChoices
import Definitions.hex_8b.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilObjectsInhabited
import Theorems.hex_a1.hex_00.Thm_GlobalTheory_Grow_IsQuotIntL1_left
import Theorems.hex_83.hex_27.Thm_GlobalTheory_Grow_RapidDec_left
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_35.hex_d3.Thm_P2M_GlobalTheory_Grow_ModGrowth__left_ad4ff7802fa8
import Theorems.hex_57.hex_6e.Thm_P2M_GlobalTheory_Grow_ModGrowth__right_4ead7db9ff11
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace PositivityTheory.ThKG.LocalRamifiedLeviRestriction
open GlobalTheory.WeilM Filter Topology ValuativeRel Matrix PositivityTheory.KCo GlobalTheory.SplitFlip
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] [T2Space k]
  {n d d₁ : ℕ} (e : Fin d₁ ⊕ Bool ≃ Fin d) {W : Type} [AddCommGroup W] [Module ℂ W]
def RI {m : ℕ} (Y : Matrix (Fin n) (Fin m) k) : Prop := ∃ R : Matrix (Fin m) (Fin n) k, Y * R = 1
def mid (Y : Matrix (Fin n) (Fin d) k) : Matrix (Fin n) (Fin d₁) k := Y.submatrix id fun s => e (.inl s)
def cl (t : Bool) (Y : Matrix (Fin n) (Fin d) k) : Fin n → k := fun i => Y i (e (.inr t))
def InP (h : Matrix (Fin d) (Fin d) k) : Prop :=
  (∀ i, i ≠ e (.inr false) → h i (e (.inr false)) = 0) ∧ valuation k (h (e (.inr false)) (e (.inr false))) = 1 ∧
    valuation k (h (e (.inr true)) (e (.inr true))) = 1 ∧
    (∀ s s', h (e (.inl s)) (e (.inl s')) = (1 : Matrix (Fin d₁) (Fin d₁) k) s s') ∧ ∀ s, h (e (.inr true)) (e (.inl s)) = 0
structure Inv (ν : kˣ →* ℂˣ) (L : (Matrix (Fin n) (Fin d) k → ℂ) →ₗ[ℂ] W) : Prop where
  left : ∀ g : GL (Fin n) k, ∀ Φ ∈ SB (Matrix (Fin n) (Fin d) k), L (omB ν 1 g 1 Φ) = L Φ
  right : ∀ h, InP e h → ∀ Φ ∈ SB (Matrix (Fin n) (Fin d) k), (fun Y : Matrix (Fin n) (Fin d) k => Φ (Y * h)) ∈ SB (Matrix (Fin n) (Fin d) k) ∧
    L (fun Y : Matrix (Fin n) (Fin d) k => Φ (Y * h)) = L Φ
variable {e} {ν : kˣ →* ℂˣ} {L : (Matrix (Fin n) (Fin d) k → ℂ) →ₗ[ℂ] W}
end PositivityTheory.ThKG.LocalRamifiedLeviRestriction


