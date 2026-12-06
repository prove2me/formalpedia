-- Prove2me | Definitions.hex_1a.hex_6c.Def_Tile_MRW20_Dominant
-- name    : Tile_MRW20_Dominant
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-13T19:48:22.227461+00:00
-- url     : https://prove2.me/theorems/1a6c662a-5c9c-45e4-b6d3-1576072cdf33
-- title:
--   Tile.MRW20.Dominant
-- statement:
--   MRW20 dominant tile `P_{m₀}` and the split of the workspace.
--
--   Definition layer of module `Tile.MRW20.Dominant` from the Lean formalization of Meunier, Regnault and Woods, *The program-size complexity of self-assembled paths* (STOC 2020, arXiv:2002.04012), repository commit `6908db938`: the module's definitions, structures and instances, together with the lemmas those definitions depend on, copied verbatim. Project imports point at the sibling definition bundles; the remaining proofs of the module are in the theorem nodes of the MRW20 mission.
-- source:
--   https://github.com/xiangyazi24/tile/blob/6908db9385738a95b98fe98a5c1a4536b898e1aa/Tile/MRW20/Dominant.lean

import Definitions.hex_c5.hex_76.Def_Tile_MRW20_Workspace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace Tile

namespace MRW20

open Geometry Geometry.Planar ATAM ATAM.Paths

variable {Label : Type*} [DecidableEq Label]

section Defs

variable {law : Model.InteractionLaw (GluePort Label)}

/-- The micro point `t` of the embedding `E[P]` (canonical micro walk of the position path). -/
def embPt (P : TypedPath 2 law) (t : ℕ) : Point :=
  MicroPath.pt (microWalk (positionPath P)) t

/-- **Row 21 (NEW-14, S18).** The supporting functional of the ray family of vector
`v = P_iP_j` from the glue column of `l^i`, at scale four:
`H₄(p) = v_x · 4p_y − v_y · (4p_x − 4x_i − 2)`.  For `v_x > 0` the ray of vector `v` through
`p` meets the line `x = x_i + 1/2` at height `s` with `H₄(p) = 4 v_x s` (`eligible_iff_ray`),
so lower rays have smaller `H₄`; the sign of `v_y` is unrestricted. -/
def H4 (P : TypedPath 2 law) (i j : ℕ) (p : Position 2) : ℤ :=
  (pathPos P j 0 - pathPos P i 0) * (4 * p 1) -
    (pathPos P j 1 - pathPos P i 1) * (4 * p 0 - 4 * pathPos P i 0 - 2)

/-- **Row 21 (mrw. 909–911).** `P_a` (`i + 1 ≤ a ≤ k`) lies on a ray of vector `P_iP_j`
that starts on `l^i` (closed, start `l^i(0)` included): the tile is east of the glue column
(`x_a > x_i`) and the ray meets that column at or below `y_i` (`H₄ ≤ 4 v_x y_i`). -/
structure Eligible (P : TypedPath 2 law) (i j k a : ℕ) : Prop where
  lo : i + 1 ≤ a
  hi : a ≤ k
  east : pathPos P i 0 < pathPos P a 0
  below : H4 P i j (pathPos P a) ≤ 4 * (pathPos P j 0 - pathPos P i 0) * pathPos P i 1

/-- **Row 21 (mrw. 909–918), the dominant index `m₀`.**  `P_m` is eligible, its ray is the
lowest one (`H₄` minimal among eligible tiles, i.e. `m` is on `ρ`), and it is the easternmost
eligible tile on that ray.  Selection criteria only (NEW-15). -/
structure IsDominant (P : TypedPath 2 law) (i j k m : ℕ) : Prop where
  eligible : Eligible P i j k m
  lowest : ∀ a, Eligible P i j k a → H4 P i j (pathPos P m) ≤ H4 P i j (pathPos P a)
  eastmost : ∀ a, Eligible P i j k a → H4 P i j (pathPos P a) = H4 P i j (pathPos P m) →
    pathPos P a 0 ≤ pathPos P m 0

/-- **Row 23 data.** The closed south ray `L_m` from `pos(P_m)` (micro points). -/
def domRay (P : TypedPath 2 law) (m : ℕ) : Set Point :=
  {x | x.1 = 4 * pathPos P m 0 ∧ x.2 ≤ 4 * pathPos P m 1}

/-- **Rows 23, 25, 27 data.** The translate `L_m + n·P_iP_j` (`n` may be negative). -/
def domRayShift (P : TypedPath 2 law) (i j m : ℕ) (n : ℤ) : Set Point :=
  {x | x.1 = 4 * (pathPos P m 0 + n * (pathPos P j 0 - pathPos P i 0)) ∧
    x.2 ≤ 4 * (pathPos P m 1 + n * (pathPos P j 1 - pathPos P i 1))}

/-- The tile point `4n` of the embedding is `pos(P_n)` at scale four. -/
theorem embPt_tile (P : TypedPath 2 law) {n : ℕ} (hn : n + 1 < P.nodes.length) :
    embPt P (4 * n) = scale4Position (pathPos P n) := by
  have := microWalk_glue (positionPath P) (c := n) (by rw [positionPath_length]; exact hn)
    (k := 0) (by norm_num)
  rw [add_zero, segPt_zero, positionPath_vertexAt P (by omega)] at this
  exact this

/-- The micro point `4c + l` (`l ≤ 4`) of the embedding lies on bond `c`. -/
theorem embPt_bond (P : TypedPath 2 law) {c : ℕ} (hc : c + 1 < P.nodes.length) {l : ℕ}
    (hl : l ≤ 4) : embPt P (4 * c + l) = segPt (pathPos P c) (pathPos P (c + 1)) l := by
  have := microWalk_glue (positionPath P) (c := c) (by rw [positionPath_length]; exact hc)
    (k := l) hl
  rw [positionPath_vertexAt P (by omega), positionPath_vertexAt P hc] at this
  exact this

/-- **Column lemma.**  A point of `E[P_{a..b}]` on the tile column `4c` lies in the cell
column of a tile `P_n`, `a ≤ n ≤ b`, with `x_n = c` and `4y_n ≤ y < 4y_n + 4`. -/
theorem embPt_column (P : TypedPath 2 law) {a b t : ℕ} (hb : b + 1 < P.nodes.length)
    (h1 : 4 * a ≤ t) (h2 : t ≤ 4 * b) {c : ℤ} (hc : (embPt P t).1 = 4 * c) :
    ∃ n, a ≤ n ∧ n ≤ b ∧ pathPos P n 0 = c ∧ 4 * pathPos P n 1 ≤ (embPt P t).2 ∧
      (embPt P t).2 < 4 * pathPos P n 1 + 4 := by
  have hq : t / 4 + 1 < P.nodes.length := by omega
  have e := embPt_bond P hq (l := t % 4) (by omega)
  rw [Nat.div_add_mod] at e
  rw [e] at hc ⊢
  rcases segPt_cases (pathPos_adjacent P hq) with ⟨a0, a1, ea⟩ | ⟨a0, a1, ea⟩ |
      ⟨a0, a1, ea⟩ | ⟨a0, a1, ea⟩ <;> rw [ea] at hc ⊢ <;> dsimp only at hc ⊢
  · exact ⟨t / 4, by omega, by omega, by omega, by omega, by omega⟩
  · exact ⟨t / 4, by omega, by omega, by omega, by omega, by omega⟩
  · exact ⟨t / 4, by omega, by omega, by omega, by omega, by omega⟩
  · by_cases hl : t % 4 = 0
    · exact ⟨t / 4, by omega, by omega, by omega, by omega, by omega⟩
    · exact ⟨t / 4 + 1, by omega, by omega, by omega, by omega, by omega⟩

end Defs

section Rows

variable {S : System 2 Label} {P : TypedPath 2 S.glue.interactionLaw} {i j k m : ℕ}

/-- **Row 23 — Claim 3.6** (mrw. 952–980).  (1) `L_{m₀}` meets `E[P_{i+1..k}]` only at
`pos(P_{m₀})`; (2) for every integer `n > 0`, `L_{m₀} + n·P_iP_j` misses `E[P_{i+1..k}]`.
`E[P_{i+1..k}]` is the micro walk between the tile points `4(i+1)` and `4k`. -/
theorem IsShield.claim36 (h : IsShield S P i j k) (hm : IsDominant P i j k m) :
    (∀ t, 4 * (i + 1) ≤ t → t ≤ 4 * k → embPt P t ∈ domRay P m →
      embPt P t = scale4Position (pathPos P m)) ∧
    ∀ n : ℕ, 0 < n → ∀ t, 4 * (i + 1) ≤ t → t ≤ 4 * k →
      embPt P t ∉ domRayShift P i j m n := by
  have hv := h.vector_east
  have hk := h.lt_len
  have hme := hm.eligible
  constructor
  · rintro t h1 h2 ⟨hx, hy⟩
    obtain ⟨n, hn1, hn2, hxn, hyn1, hyn2⟩ := embPt_column P (a := i + 1) hk h1 h2 hx
    by_cases hlt : pathPos P n 1 < pathPos P m 1
    · exfalso
      have e : H4 P i j (pathPos P n) = H4 P i j (pathPos P m) +
          4 * ((pathPos P j 0 - pathPos P i 0) * (pathPos P n 1 - pathPos P m 1)) := by
        unfold H4; rw [hxn]; ring
      have hneg : (pathPos P j 0 - pathPos P i 0) * (pathPos P n 1 - pathPos P m 1) < 0 :=
        mul_neg_of_pos_of_neg (by omega) (by omega)
      have hel : Eligible P i j k n :=
        ⟨hn1, hn2, by have := hme.east; omega, by have := hme.below; omega⟩
      have := hm.lowest n hel
      omega
    · exact Prod.ext (by rw [hx]; rfl) (by show _ = 4 * pathPos P m 1; omega)
  · rintro n hn t h1 h2 ⟨hx, hy⟩
    obtain ⟨T, hT1, hT2, hxT, hyT1, -⟩ := embPt_column P (a := i + 1) hk h1 h2 hx
    have hnv : 0 < (n : ℤ) * (pathPos P j 0 - pathPos P i 0) := mul_pos (by omega) (by omega)
    have hD : 0 ≤ (pathPos P j 0 - pathPos P i 0) *
        (pathPos P m 1 + n * (pathPos P j 1 - pathPos P i 1) - pathPos P T 1) :=
      mul_nonneg (by omega) (by linarith)
    have e : H4 P i j (pathPos P T) = H4 P i j (pathPos P m) -
        4 * ((pathPos P j 0 - pathPos P i 0) *
          (pathPos P m 1 + n * (pathPos P j 1 - pathPos P i 1) - pathPos P T 1)) := by
      unfold H4; rw [hxT]; ring
    have hel : Eligible P i j k T :=
      ⟨hT1, hT2, by have := hme.east; linarith, by have := hme.below; linarith⟩
    have h1' := hm.lowest T hel
    have h2' := hm.eastmost T hel (by linarith)
    linarith

/-- Points of bond `k` strictly between `P_k` and its midpoint are on no tile column (glue `k`
is horizontal, being visible from the north). -/
theorem IsShield.embPt_k_col (h : IsShield S P i j k) {t : ℕ} (h1 : 4 * k < t)
    (h2 : t ≤ 4 * k + 2) (c : ℤ) : (embPt P t).1 ≠ 4 * c := by
  have hk := h.lt_len
  have hkh : pathPos P (k + 1) 1 = pathPos P k 1 :=
    horizontal_of_visible (pathPos_adjacent P hk) (bond_mem P hk) h.vis_k.path
  have e := embPt_bond P (c := k) hk (l := t - 4 * k) (by omega)
  rw [show 4 * k + (t - 4 * k) = t by omega] at e
  rw [e]
  rcases segPt_cases (pathPos_adjacent P hk) with ⟨a0, a1, ea⟩ | ⟨a0, a1, ea⟩ |
      ⟨a0, a1, ea⟩ | ⟨a0, a1, ea⟩ <;> rw [ea] <;> dsimp only <;> omega

theorem IsShield.mid_k_col (h : IsShield S P i j k) :
    2 * (pathPos P k 0 + pathPos P (k + 1) 0) = 4 * pathPos P k 0 + 2 ∨
      2 * (pathPos P k 0 + pathPos P (k + 1) 0) = 4 * pathPos P k 0 - 2 := by
  have hk := h.lt_len
  have hkh : pathPos P (k + 1) 1 = pathPos P k 1 :=
    horizontal_of_visible (pathPos_adjacent P hk) (bond_mem P hk) h.vis_k.path
  rcases adjacent_coords (pathPos_adjacent P hk) with ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ <;>
    omega

/-- The core of `c^{m₀}`: `E[P]` from `pos(P_{m₀})` to the midpoint of glue `k`. -/
def IsShield.domCore (h : IsShield S P i j k) (hm : IsDominant P i j k m) : MicroPath :=
  pathSlice (microWalk (positionPath P)) (4 * m) (4 * (k - m) + 2) (by
    rw [microWalk_length, positionPath_length]
    have := h.lt_len; have := hm.eligible.hi; omega)

theorem IsShield.domCore_len (h : IsShield S P i j k) (hm : IsDominant P i j k m) :
    (h.domCore hm).len = 4 * (k - m) + 2 := pathSlice_len _ _ _ _

theorem IsShield.domCore_pt (h : IsShield S P i j k) (hm : IsDominant P i j k m) {t : ℕ}
    (ht : t ≤ 4 * (k - m) + 2) : (h.domCore hm).pt t = embPt P (4 * m + t) :=
  pathSlice_pt _ _ _ _ ht

/-- Start clearance of `c^{m₀}` (Claim 3.6 (1)): no core point lies on `L_{m₀}` below
`pos(P_{m₀})`. -/
theorem IsShield.domCore_start_clear (h : IsShield S P i j k) (hm : IsDominant P i j k m) :
    ∀ t ≤ (h.domCore hm).len, ((h.domCore hm).pt t).1 = ((h.domCore hm).pt 0).1 →
      AxisSign.negative.coefficient * (((h.domCore hm).pt t).2 - ((h.domCore hm).pt 0).2) ≤ 0 := by
  have hk := h.lt_len
  have hme := hm.eligible
  have hlo := hme.lo
  have hhi := hme.hi
  intro t ht hcol
  rw [h.domCore_len] at ht
  rw [h.domCore_pt hm ht, h.domCore_pt hm (Nat.zero_le _), add_zero,
    embPt_tile P (by omega)] at hcol ⊢
  show -1 * _ ≤ 0
  simp only [scale4Position] at hcol ⊢
  by_cases h4 : 4 * m + t ≤ 4 * k
  · by_contra hlt
    have := (h.claim36 hm).1 (4 * m + t) (by omega) h4 ⟨hcol, by omega⟩
    have := congrArg Prod.snd this
    simp only [scale4Position] at this
    omega
  · exact absurd hcol (h.embPt_k_col (by omega) (by omega) _)

/-- End clearance of `c^{m₀}`: the north visibility of glue `k`. -/
theorem IsShield.domCore_end_clear (h : IsShield S P i j k) (hm : IsDominant P i j k m) :
    ∀ t ≤ (h.domCore hm).len, ((h.domCore hm).pt t).1 = ((h.domCore hm).pt (h.domCore hm).len).1 →
      AxisSign.positive.coefficient *
        (((h.domCore hm).pt t).2 - ((h.domCore hm).pt (h.domCore hm).len).2) ≤ 0 := by
  have hk := h.lt_len
  have hhi := hm.eligible.hi
  have hlen : 2 ≤ (positionPath P).vertices.length := by rw [positionPath_length]; omega
  refine e3_clearance (h.domCore hm) .positive h.vis_k.lattice _ ?_ ?_
  · rw [h.domCore_len, h.domCore_pt hm le_rfl, show 4 * m + (4 * (k - m) + 2) = 4 * k + 2 by omega]
    exact microWalk_mid _ (by rw [positionPath_length]; exact hk)
  · intro t ht
    rw [h.domCore_len] at ht
    rw [h.domCore_pt hm ht]
    exact microWalk_hits _ hlen (by rw [positionPath_length]; omega)

/-- **Row 26 — the cut `c^{m₀}`** (mrw. 1041–1048):
`c^{m₀} = concat(L_{m₀}^←, E[P_{m₀..k}], [pos(P_k), l^k(0)], l^k)`, the south tail `L_{m₀}`,
the core `E[P]` from `pos(P_{m₀})` to the midpoint of glue `k`, the north tail `l^k`.  The
start clearance is Claim 3.6 (1), the end clearance the north visibility of glue `k`. -/
def IsShield.dominantCut (h : IsShield S P i j k) (hm : IsDominant P i j k m) : TwoEndedCut where
  core := h.domCore hm
  d0 := .negative
  d1 := .positive
  start_clear := h.domCore_start_clear hm
  end_clear := h.domCore_end_clear hm
  nondegenerate := fun _ => by decide

/-- **Row 26 — `C⁺`** (mrw. 1049–1050): the part of `C` in the closed right shore of
`c^{m₀}`. -/
def IsShield.cPlus (h : IsShield S P i j k) (hm : IsDominant P i j k m) : Set Point :=
  h.workspace ∩ {p | (h.dominantCut hm).ClosedRight p}

/-- **Row 26 — `C⁻`** (mrw. 1050): `C⁻ = (C \ C⁺) ∪ L_{m₀}`. -/
def IsShield.cMinus (h : IsShield S P i j k) (hm : IsDominant P i j k m) : Set Point :=
  (h.workspace \ h.cPlus hm) ∪ domRay P m

end Rows

end MRW20

end Tile


