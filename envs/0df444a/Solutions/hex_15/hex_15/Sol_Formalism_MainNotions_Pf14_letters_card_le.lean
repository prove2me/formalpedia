-- Prove2me | solution 1 for Formalism.MainNotions.Pf14.letters_card_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T21:36:21.331336+00:00
-- url     : https://prove2.me/submissions/271520eb-1987-42f8-848d-af27838211a7

import Definitions.hex_28.hex_82.Def_Formalism_SharpRestriction_GrowthBounds_ScaleEdges_FramesOf
import Definitions.hex_05.hex_84.Def_Formalism_PolynomialDimension_FinalNum
import Definitions.hex_4a.hex_87.Def_Formalism_SharpRestriction_GrowthBounds_ScaleEdges_GainBoundAt
import Theorems.hex_c2.hex_cf.Thm_Formalism_MainNotions_G_KapIDef_mem_Icc


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Pf14
open Formalism.MainNotions.G Formalism.MainNotions.SourceCleaning Formalism.MainNotions.G.WittFrameLocaliserOrders
variable {n' r : ℕ} [NeZero n']
namespace Formalism.MainNotions.Pf14
theorem _root_.solution {TT : Finset (Fin n')} {L₁ L₂ N₁ G' : ℕ} {F : Frames n' r}
    (hF : FramesOK TT L₁ L₂ N₁ G' F) (hG : G' ≤ n') (j : ℤ) : (F.letters j).card ≤ TT.card := by
  obtain ⟨hTT, _, hGap, _⟩ := hF
  have hn : (0 : ℤ) < n' := by exact_mod_cast NeZero.pos n'
  have hJ := hGap j
  apply Finset.card_le_card_of_injOn (posOf n')
  · intro x hx
    have hx : x ∈ F.letters j := hx
    have hm := (Finset.mem_filter.mp hx).2
    show posOf n' x ∈ TT
    rw [← hTT]
    exact hm
  · intro x hx y hy hxy
    have hx : x ∈ F.letters j := hx
    have hy : y ∈ F.letters j := hy
    have hx' := Finset.mem_Icc.mp (Finset.mem_filter.mp hx).1
    have hy' := Finset.mem_Icc.mp (Finset.mem_filter.mp hy).1
    have hv : (x % (n' : ℤ)).toNat % n' = (y % (n' : ℤ)).toNat % n' := congrArg Fin.val hxy
    have ex1 := Int.emod_nonneg x (ne_of_gt hn)
    have ex2 := Int.emod_lt_of_pos x hn
    have ey1 := Int.emod_nonneg y (ne_of_gt hn)
    have ey2 := Int.emod_lt_of_pos y hn
    have hx2 : (x % (n' : ℤ)).toNat % n' = (x % (n' : ℤ)).toNat := Nat.mod_eq_of_lt (by omega)
    have hy2 : (y % (n' : ℤ)).toNat % n' = (y % (n' : ℤ)).toNat := Nat.mod_eq_of_lt (by omega)
    have hm : x % (n' : ℤ) = y % (n' : ℤ) := by omega
    have hd : (n' : ℤ) ∣ y - x := Int.ModEq.dvd hm
    have h0 := Int.eq_zero_of_abs_lt_dvd hd (abs_lt.mpr ⟨by omega, by omega⟩)
    omega
end Formalism.MainNotions.Pf14
