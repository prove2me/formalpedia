-- Prove2me | Definitions.hex_16.hex_db.Def_Formalism_SharpRestriction_GrowthBounds_PathWeight_DvDegOtherMono
-- name    : Formalism_SharpRestriction_GrowthBounds_PathWeight_DvDegOtherMono
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-28T09:43:21.12754+00:00
-- url     : https://prove2.me/theorems/16dbf4eb-3956-483a-a205-b74341cf58d0
-- title:
--   Dv Deg Other Mono
-- statement:
--   Definitions and structural lemmas for Dv Deg Other Mono, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/PathWeight/DvDegOtherMono.lean

import Definitions.hex_65.hex_3b.Def_Formalism_SharpRestriction_GrowthBounds_PathWeight_GeneratorImageIsSymbol
import Theorems.hex_a1.hex_c8.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_window_holds_even_tops

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Classical
namespace Formalism.MainNotions.G.symbolGeneratorData
open Formalism.MainNotions.G Formalism.MainNotions.SourceCleaning Formalism.MainNotions.G.WittFrameLocaliserOrders
section Hom
variable {R : Type} [CommRing R] {ι : Type} [Fintype ι] {n : ℕ}
end Hom
section Det
variable {R : Type} [CommRing R] {ι : Type} [Fintype ι] {r : ℕ}
def dv_eA (A : Fin r → ι) : ι → ℕ := ∑ l : Fin r, Pi.single (A l) 1
end Det
section Division
variable {R0 : Type} [CommRing R0] [IsDomain R0] {ι : Type} [Fintype ι] {r : ℕ} [NeZero r]
end Division
section Seg
variable {n' r : ℕ} [NeZero n'] (F : Frames n' r)
variable {F} {L₁ N₁ : ℕ}
theorem dv_len (hV : F.Valid L₁ N₁) (hn : Even n') (hr : 1 ≤ r) (x : ℤ) (l : ℕ) (hl : l < r) :
    l < (evensBefore F x).length := by
  by_contra h
  have h1 := (window_holds_even_tops n' r F L₁ N₁ hV hn hr x l hl).2.2
  unfold Arow at h1
  rw [List.getD_eq_default _ _ (not_lt.1 h)] at h1
  exact lt_irrefl _ h1
end Seg
section SegDiv
variable {n' r : ℕ} [NeZero n'] {F : Frames n' r} {L₁ N₁ : ℕ}
variable {O : Type} [CommRing O] {K : ℕ}
variable [IsDomain O] [NeZero r] [NeZero K]
end SegDiv
end Formalism.MainNotions.G.symbolGeneratorData


