-- Prove2me | solution 1 for LateralTheory.EtaleFoundations.acyc.stair_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T22:02:52.875857+00:00
-- url     : https://prove2.me/submissions/314554f1-cc43-423e-9e39-dcfb210b3f7f

import Definitions.hex_fd.hex_a2.Def_Development_EtaleCohomology_TateTwists_TensorVanishing_TensZero
import Definitions.hex_3a.hex_a4.Def_Development_EtaleCohomology_TateTwists_TensorVanishing
import Theorems.hex_ca.hex_9b.Thm_P2M_LateralTheory_EtaleFoundations_stairPf_tens_zero__abc461997c52
import Theorems.hex_01.hex_ca.Thm_LateralTheory_EtaleFoundations_stairPf_sres_zero
import Theorems.hex_13.hex_b8.Thm_LateralTheory_EtaleFoundations_stairPf_main
import Theorems.hex_8d.hex_87.Thm_LateralTheory_EtaleFoundations_stairPf_loc_bind
import Theorems.hex_4c.hex_69.Thm_LateralTheory_EtaleFoundations_stairPf_loc_mono
import Theorems.hex_74.hex_ce.Thm_LateralTheory_EtaleFoundations_stairPf_map_res
import Theorems.hex_43.hex_10.Thm_LateralTheory_EtaleFoundations_stairPf_res_comp
import Theorems.hex_2f.hex_3b.Thm_LateralTheory_EtaleFoundations_stairPf_sec_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex GlobalTheory.EtC
open scoped TensorProduct DirectSum
noncomputable section
open LateralTheory.EtaleFoundations.acyc LateralTheory.EtaleFoundations.stairPf
namespace LateralTheory.EtaleFoundations.acyc
theorem _root_.solution (hS : Step) : LateralTheory.EtaleFoundations.acyc.stair := by
  intro R _ C J T a b _ _ τ hτ hc U n z hz
  refine loc_bind (hτ.1 U n z) fun V g hV => ?_
  obtain ⟨x, hx⟩ := hV
  have key := main hS τ a hτ hc n ((n - a + 1 - b).toNat) V x
    (fun p hp => tens_zero' (fun m => sec_zero (C := J) b
      (by have := Int.self_le_toNat (n - a + 1 - b); have := p.2; omega) m) (x p))
    (by rw [hx, map_res, hz, sres_zero])
  exact loc_mono key fun W h hy => by
    obtain ⟨y, hy⟩ := hy
    exact ⟨y, by rw [hy, hx, res_comp]⟩
end LateralTheory.EtaleFoundations.acyc
