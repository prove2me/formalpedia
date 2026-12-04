-- Prove2me | solution 1 for GlobalTheory.Proof.LatticeNormalFormUnipotent.moveBy_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T22:28:31.717688+00:00
-- url     : https://prove2.me/submissions/e85e6df1-31e4-4350-9940-f5e19671fe88

import Mathlib
import Definitions.hex_90.hex_5a.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_LatticeNormalFormUnipotent
import Definitions.hex_4e.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_LatticeNormalFormUnipotent

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Proof GlobalTheory.Proof.LatticeNormalFormUnipotent
open GlobalTheory.IndefiniteRowSideFullHecke.FlagUnipotentSemidirect Module
variable {O F Y : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field F] [Algebra O F]
  [IsFractionRing O F] [AddCommGroup Y] [Module F Y] [Module O Y] [IsScalarTower O F Y] {c : ℕ}
omit [IsDomain O] [IsDiscreteValuationRing O] [IsFractionRing O F]
namespace GlobalTheory.Proof.LatticeNormalFormUnipotent
theorem _root_.solution (g n : Y ≃ₗ[F] Y) (Λ : Submodule O Y) : moveBy (g * n) Λ = moveBy g (moveBy n Λ) := by
  unfold moveBy
  rw [← Submodule.map_comp]
  rfl
end GlobalTheory.Proof.LatticeNormalFormUnipotent
