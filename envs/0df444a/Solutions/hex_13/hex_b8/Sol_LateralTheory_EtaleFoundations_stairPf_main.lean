-- Prove2me | solution 1 for LateralTheory.EtaleFoundations.stairPf.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T22:00:11.630014+00:00
-- url     : https://prove2.me/submissions/632f374f-82bc-475c-a948-4519fcbd778b

import Definitions.hex_fd.hex_a2.Def_Development_EtaleCohomology_TateTwists_TensorVanishing_TensZero
import Definitions.hex_3a.hex_a4.Def_Development_EtaleCohomology_TateTwists_TensorVanishing
import Theorems.hex_f6.hex_36.Thm_P2M_LateralTheory_EtaleFoundations_stairPf_lift_Dm__65f95ce05d7a
import Theorems.hex_84.hex_ab.Thm_LateralTheory_EtaleFoundations_stairPf_smap_add
import Theorems.hex_c7.hex_cb.Thm_LateralTheory_EtaleFoundations_stairPf_smap_sub
import Theorems.hex_45.hex_0f.Thm_LateralTheory_EtaleFoundations_stairPf_smap_zero
import Theorems.hex_f0.hex_6a.Thm_LateralTheory_EtaleFoundations_stairPf_sres_sub
import Theorems.hex_01.hex_ca.Thm_LateralTheory_EtaleFoundations_stairPf_sres_zero
import Theorems.hex_d1.hex_ea.Thm_LateralTheory_EtaleFoundations_stairPf_lift_res
import Theorems.hex_b3.hex_44.Thm_LateralTheory_EtaleFoundations_stairPf_loc_all
import Theorems.hex_8d.hex_87.Thm_LateralTheory_EtaleFoundations_stairPf_loc_bind
import Theorems.hex_4c.hex_69.Thm_LateralTheory_EtaleFoundations_stairPf_loc_mono
import Theorems.hex_80.hex_f2.Thm_LateralTheory_EtaleFoundations_stairPf_map_dd
import Theorems.hex_74.hex_ce.Thm_LateralTheory_EtaleFoundations_stairPf_map_res
import Theorems.hex_43.hex_10.Thm_LateralTheory_EtaleFoundations_stairPf_res_comp
import Theorems.hex_2f.hex_3b.Thm_LateralTheory_EtaleFoundations_stairPf_sec_zero
import Theorems.hex_cb.hex_cc.Thm_LateralTheory_EtaleFoundations_stairPf_tens_zero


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
open LateralTheory LateralTheory.EtaleFoundations LateralTheory.EtaleFoundations.stairPf
variable {R : Type} [CommRing R] {C J T : Cx R}
namespace LateralTheory.EtaleFoundations.stairPf
theorem _root_.solution (hS : Step) (τ : Pair C J T) (a : ℤ) [C.IsStrictlyGE a] (hτ : τ.IsTensor)
    (hc : LateralTheory.EtaleFoundations.acyc.ColExact C J) (n : ℤ) :
    ∀ k : ℕ, ∀ (V : Scheme.{0}) (x : Tens C J V n), (∀ p : Ix n, p.1.2 < n - a + 1 - k → x p = 0) →
      Sec.map (T.d n (n + 1)) (τ.lift V n x) = 0 →
      Loc V fun W h => ∃ y : Sec (T.X (n - 1)) W, Sec.map (T.d (n - 1) n) y = Sec.res h (τ.lift V n x) := by
  intro k
  induction k with
  | zero =>
    intro V x hx _
    obtain rfl : x = 0 := DFinsupp.ext fun p => by
      by_cases hp : p.1.2 < n - a + 1 - ((0 : ℕ) : ℤ)
      · exact hx p hp
      · exact tens_zero (fun m => sec_zero a (by have := p.2; push_cast at hp; omega) m) (x p)
    exact loc_all fun W h => ⟨0, by rw [smap_zero, map_zero, sres_zero]⟩
  | succ k ih =>
    intro V x hx hd
    refine loc_bind (hS R τ hτ hc n (n - a + 1 - ((k + 1 : ℕ) : ℤ)) V x hx hd) fun W h hW => ?_
    obtain ⟨x', Y, hv, he⟩ := hW
    have hl : τ.lift W n x' = Sec.res h (τ.lift V n x) - Sec.map (T.d (n - 1) n) (τ.lift W (n - 1) Y) := by
      rw [← lift_res, he, map_add, lift_Dm']; abel
    have hd' : Sec.map (T.d n (n + 1)) (τ.lift W n x') = 0 := by
      rw [hl, smap_sub, map_res, hd, sres_zero, map_dd, sub_zero]
    refine loc_mono (ih W x' (fun p hp => hv p (by push_cast at hp ⊢; omega)) hd') fun W' h' hy => ?_
    obtain ⟨y, hy⟩ := hy
    refine ⟨y + Sec.res h' (τ.lift W (n - 1) Y), ?_⟩
    rw [smap_add, map_res, hy, hl, sres_sub, res_comp]; abel
end LateralTheory.EtaleFoundations.stairPf
