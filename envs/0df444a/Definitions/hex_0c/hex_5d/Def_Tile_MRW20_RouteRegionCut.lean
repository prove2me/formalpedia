-- Prove2me | Definitions.hex_0c.hex_5d.Def_Tile_MRW20_RouteRegionCut
-- name    : Tile_MRW20_RouteRegionCut
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-13T19:52:25.444774+00:00
-- url     : https://prove2.me/theorems/0c5da7f8-b671-4d85-922a-7692639df4ed
-- title:
--   Tile.MRW20.RouteRegionCut
-- statement:
--   Claim 3.13: the route cut `ρ`.
--
--   Definition layer of module `Tile.MRW20.RouteRegionCut` from the Lean formalization of Meunier, Regnault and Woods, *The program-size complexity of self-assembled paths* (STOC 2020, arXiv:2002.04012), repository commit `6908db938`: the module's definitions, structures and instances, together with the lemmas those definitions depend on, copied verbatim. Project imports point at the sibling definition bundles; the remaining proofs of the module are in the theorem nodes of the MRW20 mission.
-- source:
--   https://github.com/xiangyazi24/tile/blob/6908db9385738a95b98fe98a5c1a4536b898e1aa/Tile/MRW20/RouteRegionCut.lean

/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

import Definitions.hex_3f.hex_c5.Def_Tile_MRW20_Route_Contacts

namespace Tile

namespace MRW20

namespace Route

open Geometry Geometry.Planar ATAM ATAM.Paths

variable {Label : Type*} [DecidableEq Label]

set_option linter.unusedSectionVars false

section RouteCut

variable {law : Model.InteractionLaw (GluePort Label)}

/-- `M = 2 + 4(N − 1)`: the core index of `4·W_N` in `ρ`. -/
def rcM (W : LatticePath 2) : ℕ := 2 + 4 * (W.vertices.length - 1)

/-- **The core of the route cut `ρ`**, as a point function on `0..M + 2`: the entry half bond
from the midpoint of glue `i` to `4·P_{i+1}`, then `E[W]`, then the terminal half segment to the
column of `l^k`. -/
def rcF (P : TypedPath 2 law) (i k : ℕ) (W : LatticePath 2) (u : ℕ) : Point :=
  if u ≤ 2 then Ppt P (4 * i + 2 + u)
  else if u ≤ rcM W then Wpt W (u - 2)
  else segPt (lastV W) (tstar P k W) (u - rcM W)

variable {S : System 2 Label} {P : TypedPath 2 S.glue.interactionLaw} {i j k : ℕ}
  {h : IsShield S P i j k} {W : LatticePath 2}

section Basic

variable (hW : ContactWalk h W)

include hW

theorem rc_len_pos : 0 < W.vertices.length := List.length_pos_iff.mpr W.ne_nil

theorem rc_Ppt_entry {u : ℕ} (hu : u ≤ 2) :
    Ppt P (4 * i + 2 + u) = segPt (pathPos P i) (pathPos P (i + 1)) (2 + u) := by
  rw [show 4 * i + 2 + u = 4 * i + (2 + u) by omega]
  exact Ppt_seg P h.east_i.1 (by omega)

theorem rc_Wpt_zero : Wpt W 0 = scale4Position (pathPos P (i + 1)) := by
  unfold Wpt
  have := mw_vertex W (n := 0) (rc_len_pos hW)
  rw [Nat.mul_zero] at this
  rw [this, hW.head]

theorem rc_Ppt_two : Ppt P (4 * i + 2 + 2) = scale4Position (pathPos P (i + 1)) := by
  rw [show 4 * i + 2 + 2 = 4 * (i + 1) by ring]
  exact Ppt_vertex P (by have := h.lt_len; have := h.lt_ik; omega)

theorem rc_Wpt_N : Wpt W (4 * (W.vertices.length - 1)) = scale4Position (lastV W) := by
  unfold Wpt
  rw [mw_vertex W (n := W.vertices.length - 1) (by have := rc_len_pos hW; omega)]
  rfl

theorem rcF_A {u : ℕ} (hu : u ≤ 2) : rcF P i k W u = Ppt P (4 * i + 2 + u) := by
  unfold rcF; rw [if_pos hu]

theorem rcF_B {u : ℕ} (h1 : 2 ≤ u) (h2 : u ≤ rcM W) : rcF P i k W u = Wpt W (u - 2) := by
  unfold rcF
  by_cases hu : u ≤ 2
  · rw [if_pos hu]
    obtain rfl : u = 2 := by omega
    rw [rc_Ppt_two hW, Nat.sub_self, rc_Wpt_zero hW]
  · rw [if_neg hu, if_pos h2]

theorem rcF_T {u : ℕ} (h2 : rcM W ≤ u) :
    rcF P i k W u = segPt (lastV W) (tstar P k W) (u - rcM W) := by
  have hM : rcM W = 2 + 4 * (W.vertices.length - 1) := rfl
  by_cases hu : u ≤ rcM W
  · obtain rfl : u = rcM W := by omega
    rw [Nat.sub_self, segPt_zero, rcF_B hW (by omega) le_rfl,
      show rcM W - 2 = 4 * (W.vertices.length - 1) by omega, rc_Wpt_N hW]
  · unfold rcF
    rw [if_neg (by omega), if_neg hu]

end Basic

section Cross

variable (hW : ContactWalk h W)

include hW

/-- An interior point of the terminal half segment is on no bond of `W` (the copy of
`T_not_W` of `Route/ContactCut` without the inversion data). -/
theorem rc_T_not_W {g : ℕ} (hg : g + 1 < W.vertices.length) {σ v : ℕ} (hσ : σ ≤ 4)
    (hv0 : 0 < v) (hv : v < 4) :
    segPt (lastV W) (tstar P k W) v ≠ segPt (W.vertexAt g) (W.vertexAt (g + 1)) σ := by
  intro hc
  have hs := sym2_of_segPt (adj_tstar hW) (W.adjacent_vertexAt hg) hv0 hv hσ hc
  have hN : g + 2 = W.vertices.length := by
    rcases Sym2.eq_iff.mp hs with ⟨h1, -⟩ | ⟨h1, -⟩
    · have := W.vertexAt_inj (by omega) (by omega) h1
      omega
    · have := W.vertexAt_inj (by omega) hg h1
      omega
  have hmid := segPt_two_of_sym2 hs
  rw [segPt_tstar_two hW] at hmid
  rcases lt_or_eq_of_le hW.term_y with hlt | heq
  · apply (bond_avoids_rays h (W.adjacent_vertexAt hg) (hW.bond_right g hg) (σ := 2)
      (by norm_num)).2
    rw [← hmid]
    exact (onRay1_iff h _).mpr ⟨by rw [cut_X1 h], by rw [cut_y1 h]; exact hlt⟩
  · have hk : segPt (W.vertexAt g) (W.vertexAt (g + 1)) 2 =
        segPt (pathPos P k) (pathPos P (k + 1)) 2 := by
      rw [← hmid, segPt_two, ← heq]
      rfl
    exact hW.last_ne g hN (sym2_of_segPt (W.adjacent_vertexAt hg)
      (pathPos_adjacent P h.lt_len) (by norm_num) (by norm_num) (by norm_num) hk)

theorem rc_cross_AB {u v : ℕ} (hu : u ≤ 2) (hv : v ≤ 4 * (W.vertices.length - 1))
    (hc : Ppt P (4 * i + 2 + u) = Wpt W v) : u = 2 ∧ v = 0 := by
  have hlen := h.lt_len
  have hik := h.lt_ik
  by_cases hu2 : u = 2
  · subst hu2
    rw [rc_Ppt_two hW, ← rc_Wpt_zero hW] at hc
    unfold Wpt at hc
    exact ⟨rfl, (mw_inj W (by omega) hv hc).symm⟩
  · exfalso
    rw [rc_Ppt_entry hW hu] at hc
    unfold Wpt at hc
    rw [mw_pt W hv] at hc
    rcases seg_meet (σ := 2 + u) (by omega) (Nat.mod_lt v (by norm_num))
        (fun _ => pathPos_adjacent P (by omega)) (fun _ => W.adjacent_vertexAt (by omega)) hc with
      ⟨h0, -, -⟩ | ⟨-, h0', hfg, -⟩
    · omega
    · rcases hfg with hfg | hfg
      · exact hW.not_i _ (by omega) hfg.symm
      · exact hW.not_i _ (by omega) hfg.symm

theorem rc_cross_AT {u v : ℕ} (hu : u ≤ 2) (hv : v ≤ 2)
    (hc : Ppt P (4 * i + 2 + u) = segPt (lastV W) (tstar P k W) v) :
    u = 2 ∧ v = 0 ∧ W.vertices.length = 1 := by
  have hlen := h.lt_len
  have hik := h.lt_ik
  have hN := rc_len_pos hW
  by_cases hv0 : v = 0
  · subst hv0
    rw [segPt_zero] at hc
    by_cases hu2 : u = 2
    · subst hu2
      rw [rc_Ppt_two hW] at hc
      have e1 := scale4_inj hc
      have e2 : W.vertexAt (W.vertices.length - 1) = W.vertexAt 0 := by
        rw [hW.head]; exact e1.symm
      have := W.vertexAt_inj (by omega) hN e2
      exact ⟨rfl, rfl, by omega⟩
    · exfalso
      rw [rc_Ppt_entry hW hu] at hc
      have := (segPt_tile (pathPos_adjacent P (a := i) (by omega)) (k := 2 + u) (by omega)
        (c := lastV W 0) (r := lastV W 1) hc).1
      omega
  · exfalso
    by_cases hu2 : u = 2
    · subst hu2
      rw [rc_Ppt_two hW] at hc
      exact absurd (segPt_tile (adj_tstar hW) (k := v) (by omega)
        (c := pathPos P (i + 1) 0) (r := pathPos P (i + 1) 1) hc.symm).1 hv0
    · rw [rc_Ppt_entry hW hu] at hc
      have hs := sym2_of_segPt (adj_tstar hW) (pathPos_adjacent P (a := i) (by omega))
        (Nat.pos_of_ne_zero hv0) (by omega) (by omega) hc.symm
      have hmid := segPt_two_of_sym2 hs
      rw [segPt_tstar_two hW] at hmid
      have hcp : h.cut.core.pt 0 = ((glueMid P k).1, 4 * lastV W 1) := by
        rw [cut_core_pt h (u := 0) (Nat.zero_le _), Nat.add_zero,
          Ppt_seg P (n := i) (σ := 2) (by omega) (by norm_num), ← hmid]
      have := cut_col_X1_eq h (u := 0) (Nat.zero_le _) (by rw [hcp]) (by rw [hcp]; exact hW.term_y)
      rw [cut_m h] at this
      omega

theorem rc_cross_BT {u v : ℕ} (hu : u ≤ 4 * (W.vertices.length - 1)) (hv : v ≤ 2)
    (hc : Wpt W u = segPt (lastV W) (tstar P k W) v) :
    v = 0 ∧ u = 4 * (W.vertices.length - 1) := by
  have hN := rc_len_pos hW
  by_cases hv0 : v = 0
  · subst hv0
    rw [segPt_zero, ← rc_Wpt_N hW] at hc
    exact ⟨rfl, mw_inj W hu le_rfl hc⟩
  · exfalso
    by_cases h2 : 2 ≤ W.vertices.length
    · obtain ⟨g, σ, hg, hσ, -, eg⟩ := mw_bond W h2 (t := u) hu
      unfold Wpt at hc
      rw [eg] at hc
      exact rc_T_not_W hW hg hσ (Nat.pos_of_ne_zero hv0) (by omega) hc.symm
    · have hu0 : u = 0 := by omega
      subst hu0
      have hW0 : Wpt W 0 = scale4Position (lastV W) := by
        have := rc_Wpt_N hW; rwa [show 4 * (W.vertices.length - 1) = 0 by omega] at this
      rw [hW0] at hc
      exact absurd (segPt_tile (adj_tstar hW) (k := v) (by omega)
        (c := lastV W 0) (r := lastV W 1) hc.symm).1 hv0

end Cross

section Build

variable (hW : ContactWalk h W)

include hW

theorem rcF_step {u : ℕ} (hu : u < rcM W + 2) :
    UnitStep (rcF P i k W u) (rcF P i k W (u + 1)) := by
  have hlen := h.lt_len
  have hik := h.lt_ik
  have hM : rcM W = 2 + 4 * (W.vertices.length - 1) := rfl
  by_cases h1 : u + 1 ≤ 2
  · rw [rcF_A hW (u := u) (by omega), rcF_A hW (u := u + 1) h1,
      show 4 * i + 2 + (u + 1) = 4 * i + 2 + u + 1 by omega]
    exact mw_step _ (by rw [positionPath_length]; omega)
  · by_cases h2 : u + 1 ≤ rcM W
    · rw [rcF_B hW (u := u) (by omega) (by omega), rcF_B hW (u := u + 1) (by omega) h2,
        show u + 1 - 2 = u - 2 + 1 by omega]
      exact mw_step _ (by omega)
    · rw [rcF_T hW (u := u) (by omega), rcF_T hW (u := u + 1) (by omega),
        show u + 1 - rcM W = u - rcM W + 1 by omega]
      exact segPt_unitStep (adj_tstar hW) _

theorem rcF_inj {u u' : ℕ} (hu : u ≤ rcM W + 2) (hu' : u' ≤ rcM W + 2)
    (hc : rcF P i k W u = rcF P i k W u') : u = u' := by
  have hlen := h.lt_len
  have hik := h.lt_ik
  have hM : rcM W = 2 + 4 * (W.vertices.length - 1) := rfl
  have regions : ∀ x, x ≤ rcM W + 2 → x ≤ 2 ∨ (2 ≤ x ∧ x ≤ rcM W) ∨ rcM W ≤ x := by
    intro x _; omega
  have AA : ∀ x y, x ≤ 2 → y ≤ 2 → rcF P i k W x = rcF P i k W y → x = y := by
    intro x y hx hy hxy
    rw [rcF_A hW hx, rcF_A hW hy] at hxy
    have := Ppt_inj P (by omega) (by omega) hxy
    omega
  have BB : ∀ x y, 2 ≤ x → x ≤ rcM W → 2 ≤ y → y ≤ rcM W →
      rcF P i k W x = rcF P i k W y → x = y := by
    intro x y hx1 hx2 hy1 hy2 hxy
    rw [rcF_B hW hx1 hx2, rcF_B hW hy1 hy2] at hxy
    have := mw_inj W (by omega) (by omega) hxy
    omega
  have TT : ∀ x y, rcM W ≤ x → x ≤ rcM W + 2 → rcM W ≤ y → y ≤ rcM W + 2 →
      rcF P i k W x = rcF P i k W y → x = y := by
    intro x y hx1 hx2 hy1 hy2 hxy
    rw [rcF_T hW hx1, rcF_T hW hy1] at hxy
    have := segPt_index_inj (adj_tstar hW) hxy
    omega
  have AB : ∀ x y, x ≤ 2 → 2 ≤ y → y ≤ rcM W →
      rcF P i k W x = rcF P i k W y → x = y := by
    intro x y hx hy1 hy2 hxy
    rw [rcF_A hW hx, rcF_B hW hy1 hy2] at hxy
    have := rc_cross_AB hW hx (by omega) hxy
    omega
  have AT : ∀ x y, x ≤ 2 → rcM W ≤ y → y ≤ rcM W + 2 →
      rcF P i k W x = rcF P i k W y → x = y := by
    intro x y hx hy1 hy2 hxy
    rw [rcF_A hW hx, rcF_T hW hy1] at hxy
    have := rc_cross_AT hW hx (by omega) hxy
    omega
  have BT : ∀ x y, 2 ≤ x → x ≤ rcM W → rcM W ≤ y → y ≤ rcM W + 2 →
      rcF P i k W x = rcF P i k W y → x = y := by
    intro x y hx1 hx2 hy1 hy2 hxy
    rw [rcF_B hW hx1 hx2, rcF_T hW hy1] at hxy
    have := rc_cross_BT hW (by omega) (by omega) hxy
    omega
  rcases regions u hu with r | r | r <;> rcases regions u' hu' with r' | r' | r'
  · exact AA _ _ r r' hc
  · exact AB _ _ r r'.1 r'.2 hc
  · exact AT _ _ r r' hu' hc
  · exact (AB _ _ r' r.1 r.2 hc.symm).symm
  · exact BB _ _ r.1 r.2 r'.1 r'.2 hc
  · exact BT _ _ r.1 r.2 r' hu' hc
  · exact (AT _ _ r' r hu hc.symm).symm
  · exact (BT _ _ r'.1 r'.2 r hu hc.symm).symm
  · exact TT _ _ r hu r' hu' hc

theorem rcF_zero : rcF P i k W 0 = h.cut.core.pt 0 := by
  rw [rcF_A hW (u := 0) (Nat.zero_le _), cut_core_pt h (u := 0) (Nat.zero_le _)]

/-- A point of `E[W]` is a micro point `σ ≤ 4` of some bond of `W`, or `4·W_0` when `W` has a
single vertex. -/
theorem rc_W_point {u : ℕ} (hu : u ≤ 4 * (W.vertices.length - 1)) :
    (∃ g σ, g + 1 < W.vertices.length ∧ σ ≤ 4 ∧ Wpt W u = segPt (W.vertexAt g) (W.vertexAt (g + 1)) σ) ∨
      (W.vertices.length = 1 ∧ Wpt W u = scale4Position (pathPos P (i + 1))) := by
  by_cases h2 : 2 ≤ W.vertices.length
  · obtain ⟨g, σ, hg, hσ, -, eg⟩ := mw_bond W h2 (t := u) hu
    exact Or.inl ⟨g, σ, hg, hσ, eg⟩
  · have hN := rc_len_pos hW
    right
    refine ⟨by omega, ?_⟩
    rw [show u = 0 by omega]
    exact rc_Wpt_zero hW

theorem rcF_start_clear {u : ℕ} (hu : u ≤ rcM W + 2)
    (hx : (rcF P i k W u).1 = (rcF P i k W 0).1) : (rcF P i k W 0).2 ≤ (rcF P i k W u).2 := by
  have hlen := h.lt_len
  have hik := h.lt_ik
  have hM : rcM W = 2 + 4 * (W.vertices.length - 1) := rfl
  rw [rcF_zero hW] at hx ⊢
  rcases (show u ≤ 2 ∨ (2 ≤ u ∧ u ≤ rcM W) ∨ rcM W ≤ u by omega) with r | r | r
  · rw [rcF_A hW r, ← cut_core_pt h (u := u) (by omega)] at hx ⊢
    exact cut_col_X0 h (by rw [cut_m h]; omega) hx
  · rw [rcF_B hW r.1 r.2] at hx ⊢
    rcases rc_W_point hW (u := u - 2) (by omega) with ⟨g, σ, hg, hσ, eg⟩ | ⟨-, eg⟩
    · rw [eg] at hx ⊢
      by_contra hlt
      exact (bond_avoids_rays h (W.adjacent_vertexAt hg) (hW.bond_right g hg) hσ).1
        ((onRay0_iff h _).mpr ⟨hx, not_le.mp hlt⟩)
    · rw [eg, ← rc_Ppt_two hW, ← cut_core_pt h (u := 2) (by omega)] at hx ⊢
      exact cut_col_X0 h (by rw [cut_m h]; omega) hx
  · rw [rcF_T hW r, segPt_tstar, cut_pt0 h] at hx ⊢
    simp only at hx ⊢
    have hY := hW.term_y
    have hc0 := cut_col_X1 h (u := 0) (Nat.zero_le _)
    rw [cut_pt0 h] at hc0
    simp only at hc0
    rcases tδ_cases hW with ⟨hd, hX⟩ | ⟨hd, hX⟩ <;> rw [hd] at hx <;>
      have := hc0 (by omega) <;> omega

theorem rcF_end_clear {u : ℕ} (hu : u ≤ rcM W + 2)
    (hx : (rcF P i k W u).1 = (rcF P i k W (rcM W + 2)).1) :
    (rcF P i k W u).2 ≤ (rcF P i k W (rcM W + 2)).2 := by
  have hlen := h.lt_len
  have hik := h.lt_ik
  have hM : rcM W = 2 + 4 * (W.vertices.length - 1) := rfl
  rw [rcF_T hW (u := rcM W + 2) (by omega), show rcM W + 2 - rcM W = 2 by omega,
    segPt_tstar_two hW] at hx ⊢
  simp only at hx ⊢
  have hY := hW.term_y
  rcases (show u ≤ 2 ∨ (2 ≤ u ∧ u ≤ rcM W) ∨ rcM W ≤ u by omega) with r | r | r
  · rw [rcF_A hW r, ← cut_core_pt h (u := u) (by omega)] at hx ⊢
    have := cut_col_X1 h (u := u) (by rw [cut_m h]; omega) hx
    omega
  · rw [rcF_B hW r.1 r.2] at hx ⊢
    rcases rc_W_point hW (u := u - 2) (by omega) with ⟨g, σ, hg, hσ, eg⟩ | ⟨-, eg⟩
    · rw [eg] at hx ⊢
      by_contra hlt
      exact (bond_avoids_rays h (W.adjacent_vertexAt hg) (hW.bond_right g hg) hσ).2
        ((onRay1_iff h _).mpr ⟨by rw [cut_X1 h]; exact hx, by rw [cut_y1 h]; omega⟩)
    · rw [eg, ← rc_Ppt_two hW, ← cut_core_pt h (u := 2) (by omega)] at hx ⊢
      have := cut_col_X1 h (u := 2) (by rw [cut_m h]; omega) hx
      omega
  · simp only [rcF_T hW r, segPt_tstar, le_refl]

/-- **The route cut `ρ`** (mrw. 1349–1355) as a `TwoEndedCut`: south start tail `l^i`, core
`[l^i(0), r_0] ∪ E[W] ∪ [W_N, l^k(z)]`, north end tail `l^k_z`. -/
def rcCut : TwoEndedCut where
  core := ofPoints (rcF P i k W) (rcM W + 2) (fun _ hu => rcF_step hW hu)
    (fun _ _ hu hu' hc => rcF_inj hW hu hu' hc)
  d0 := .negative
  d1 := .positive
  start_clear := by
    intro u hu hx
    rw [ofPoints_len] at hu
    rw [ofPoints_pt _ _ _ _ hu, ofPoints_pt _ _ _ _ (Nat.zero_le _)] at hx ⊢
    have := rcF_start_clear hW hu hx
    show -1 * _ ≤ (0 : ℤ)
    omega
  end_clear := by
    intro u hu hx
    rw [ofPoints_len] at hu hx ⊢
    rw [ofPoints_pt _ _ _ _ hu, ofPoints_pt _ _ _ _ le_rfl] at hx ⊢
    have := rcF_end_clear hW hu hx
    show 1 * _ ≤ (0 : ℤ)
    omega
  nondegenerate := fun _ => by decide

theorem rcCut_d0 : (rcCut hW).d0 = .negative := rfl

theorem rcCut_d1 : (rcCut hW).d1 = .positive := rfl

theorem rcCut_d0_coeff : (rcCut hW).d0.coefficient = -1 := rfl

theorem rcCut_d1_coeff : (rcCut hW).d1.coefficient = 1 := rfl

end Build

end RouteCut

end Route

end MRW20

end Tile


