-- Prove2me | Definitions.hex_dd.hex_f6.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_TeichmullerRootsUnity_RootsUnityPullback_IsMuMmG
-- name    : Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_TeichmullerRootsUnity_RootsUnityPullback_IsMuMmG
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-19T00:26:10.532182+00:00
-- url     : https://prove2.me/theorems/ddf656e9-e732-5716-9e09-73fab109bdc4
-- title:
--   Is Mu Mm G
-- statement:
--   Definitions and structural lemmas for Is Mu Mm G, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/TeichmullerRootsUnity/RootsUnityPullback/IsMuMmG.lean

import Definitions.hex_14.hex_ea.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_TeichmullerRootsUnity_RootsUnityPullback_MmPull
import Theorems.hex_7d.hex_e7.Thm_GroundTheory_LocalField_FormalGroup_IsTwistedLift_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000
noncomputable section
open CategoryTheory Limits AlgebraicGeometry TensorProduct GroundTheory.PAdicHodge GlobalTheory.LogCris DividedPowers
namespace CrystallineSemistableComparison.crystallineComparison.PinP
section
variable {O : Type} [CommRing O] (F : B.Fn O) {b₀ b₁ : Base} {h₀ : b₀.t = 1} {h₁ : b₁.t = 1} {κ₀ : O →+* b₀.R ⧸ b₀.I}
  {κ₁ κm : O →+* b₁.R ⧸ b₁.I} {Λ₀ Λ₁ : Type} [CommRing Λ₀] [CommRing Λ₁] {c₀ : Λ₀ →+* b₀.R} {c₁ : Λ₁ →+* b₁.R} {w : Λ₀ →+* Λ₁}
def IsMuG (wn : b₀.R →+* b₁.R) (e : ℕ) (m : CH.Mor (B.OM (F.cr b₀ h₀ κ₀) c₀) (B.OM (F.cr b₁ h₁ κ₁) c₁) w) : Prop :=
  ∃ η : ∀ T, (m.G.obj T).B ≃+* T.B, (∀ T (x : (m.G.obj T).B), (show T.B from m.τ T x) = η T x) ∧
    (∀ T, IsDPMorphism (m.G.obj T).δ T.δ (η T).toRingHom) ∧ (∀ T, (m.G.obj T).J.map (η T).toRingHom = T.J) ∧
    (∀ T w, η T ((m.G.obj T).i w) = T.i (wn w)) ∧
    ∀ T (h : (m.G.obj T).J ≤ T.J.comap (η T).toRingHom) (φ : T.B ⧸ T.J →+* T.B ⧸ T.J), (∀ x, φ x = x ^ e) →
      F.Pt.map (CommRingCat.ofHom (Ideal.quotientMap T.J (η T).toRingHom h)) (m.G.obj T).y.1.2 =
        F.Pt.map (CommRingCat.ofHom φ) T.y.1.2
end
variable {l : ℕ} [Fact l.Prime] {K : IntermediateField ℚ_[l] (PadicAlgCl l)}
end CrystallineSemistableComparison.crystallineComparison.PinP
end


