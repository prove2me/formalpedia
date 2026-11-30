-- Prove2me | solution 1 for GlobalTheory.ZH.FreeNear.sum_char_comp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T14:55:38.457079+00:00
-- url     : https://prove2.me/submissions/8495687c-ba2e-41e1-baac-1d193d894e8f

import Mathlib
import Definitions.hex_00.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_ArithBase
import Definitions.hex_e9.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsBasisAdaptedToIdempotents
import Definitions.hex_28.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsBasisLatticeNear

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.ZH
open Classical
open GlobalTheory GlobalTheory.ZH GlobalTheory.ZH.FreeNear
variable {o A G B : Type} [CommRing o] [IsDomain o] [Ring A] [Algebra o A] [AddCommGroup G] [Fintype G]
  [AddCommGroup B]
namespace GlobalTheory.ZH.FreeNear
theorem _root_.solution (ψ : AddChar B o) (hψ : ∀ a, ψ a = 1 → a = 0) (c : G →+ B) :
    ∑ t, ψ (c t) = if c = 0 then (Fintype.card G : o) else 0 := by
  have h := AddChar.sum_eq_ite (ψ.compAddMonoidHom c)
  simp only [AddChar.compAddMonoidHom_apply] at h
  rw [h]
  refine if_congr ⟨fun h0 => ?_, fun h0 => ?_⟩ rfl rfl
  · ext t
    exact hψ _ (by simpa using DFunLike.congr_fun h0 t)
  · ext t
    simp [h0]
end GlobalTheory.ZH.FreeNear
