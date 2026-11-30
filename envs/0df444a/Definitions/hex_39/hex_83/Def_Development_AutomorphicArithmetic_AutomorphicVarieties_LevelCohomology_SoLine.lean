-- Prove2me | Definitions.hex_39.hex_83.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LevelCohomology_SoLine
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_LevelCohomology_SoLine
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-29T14:06:51.644692+00:00
-- url     : https://prove2.me/theorems/398397b9-b9ee-5b85-88ff-c2dcbe5a5237
-- title:
--   So Line
-- statement:
--   Definitions and structural lemmas for So Line, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LevelCohomology/SoLine.lean

import Definitions.hex_7d.hex_5b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LevelCohomology_SoDefs
import Definitions.hex_fb.hex_0e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeDeformations_IsCharZeroPt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open IsLocalRing UpperTheory.V.UnitaryThreeInertia
namespace UpperTheory.V.X
variable {O : Type} [CommRing O] [IsLocalRing O] {G Γ : Type} [Group G] [Group Γ] {ι : Type} (F : Frame O G Γ ι)
def etaO : Γ →* Oˣ := (Units.map (Int.castRingHom O).toMonoidHom).comp F.η
def lineChar (j : ℤ) (s : ℕ) : Γ →* Oˣ := F.Ψ ^ j * etaO F ^ s
def LineVan [TopologicalSpace Γ] (j : ℤ) (θ : Γ →* Oˣ) : Prop :=
  ∀ z : Γ → O, Coc θ z → Alg.AdicCont (maximalIdeal O) z →
    (∀ v ∉ F.Tb, ∀ s ∈ F.Nv v, z (F.loc v s) = 0) →
    (j = 0 → ∀ v ∈ F.Tb, ∀ s ∈ F.Iv v, z (F.loc v s) = 0) →
    (j < 0 → ∃ y : O, ∀ g : F.D F.vl, F.ηv F.vl g = 1 → z (F.loc _ g) = (θ (F.loc _ g) : O) * y - y) →
    CobOn θ z ⊤
end UpperTheory.V.X
end


