-- Prove2me | solution 1 for HeightCancellation.G.bd_blk
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T11:58:34.520478+00:00
-- url     : https://prove2.me/submissions/b2e6dc90-b614-48a7-a7ce-ac4221e5c6ae

import Definitions.hex_06.hex_83.Def_Development_WeilBound_CoreStatements_JacobiBlockDeterminants_ExistsColFrame
import Definitions.hex_15.hex_38.Def_Development_WeilBound_CoreStatements_JacobiBlockDeterminants_DetInvNe
import Theorems.hex_56.hex_ae.Thm_HeightCancellation_G_blk_apply
import Theorems.hex_73.hex_b9.Thm_GlobalTheory_Retract_surjective


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open HeightCancellation HeightCancellation.G
open AlgebraicGeometry CategoryTheory NumberField Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB
open SquareStatements.Sing
open scoped ComplexOrder
variable {R : Type} [CommRing R] {p q : ℕ}
namespace HeightCancellation.G
theorem _root_.solution (a : Matrix (Fin q) (Fin q) R) (b : Matrix (Fin p) (Fin p) R) : IsBlockDiag p (blk a b) := by
  intro s t h
  obtain ⟨s, rfl⟩ := (blockEquiv p q).surjective s
  obtain ⟨t, rfl⟩ := (blockEquiv p q).surjective t
  rw [blk_apply]
  rcases s with s | s <;> rcases t with t | t
  · exact absurd (show (s : ℕ) < p + q - p ↔ (t : ℕ) < p + q - p by omega) h
  · rfl
  · rfl
  · exact absurd (show q + (s : ℕ) < p + q - p ↔ q + (t : ℕ) < p + q - p by omega) h
end HeightCancellation.G
