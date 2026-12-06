-- Prove2me | Definitions.hex_c5.hex_76.Def_Tile_MRW20_Workspace
-- name    : Tile_MRW20_Workspace
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-13T19:45:01.090203+00:00
-- url     : https://prove2.me/theorems/c5763a4d-c06f-4bb2-a372-626b3adea419
-- title:
--   Tile.MRW20.Workspace
-- statement:
--   MRW20 workspace: the curve `c`, the region `D`.
--
--   Definition layer of module `Tile.MRW20.Workspace` from the Lean formalization of Meunier, Regnault and Woods, *The program-size complexity of self-assembled paths* (STOC 2020, arXiv:2002.04012), repository commit `6908db938`: the module's definitions, structures and instances, together with the lemmas those definitions depend on, copied verbatim. Project imports point at the sibling definition bundles; the remaining proofs of the module are in the theorem nodes of the MRW20 mission.
-- source:
--   https://github.com/xiangyazi24/tile/blob/6908db9385738a95b98fe98a5c1a4536b898e1aa/Tile/MRW20/Workspace.lean

import Definitions.hex_b4.hex_d2.Def_Tile_MRW20_Shield

namespace Tile

namespace MRW20

open Geometry Geometry.Planar ATAM ATAM.Paths

variable {Label : Type*} [DecidableEq Label]

/-- A micro-walk point of positive index lies on the bond `c` at index `l ∈ [1, 4]`. -/
theorem microWalk_pt_bond (L : LatticePath 2) {t : ℕ} (h1 : 1 ≤ t)
    (ht : t ≤ 4 * (L.vertices.length - 1)) :
    ∃ c l, c + 1 < L.vertices.length ∧ 1 ≤ l ∧ l ≤ 4 ∧ t = 4 * c + l ∧
      MicroPath.pt (microWalk L) t = segPt (L.vertexAt c) (L.vertexAt (c + 1)) l := by
  refine ⟨(t - 1) / 4, t - 4 * ((t - 1) / 4), by omega, by omega, by omega, by omega, ?_⟩
  have := microWalk_glue L (c := (t - 1) / 4) (by omega) (k := t - 4 * ((t - 1) / 4)) (by omega)
  rwa [show 4 * ((t - 1) / 4) + (t - 4 * ((t - 1) / 4)) = t by omega] at this

section Claim32

variable {S : System 2 Label} {P : TypedPath 2 S.glue.interactionLaw} {i j k : ℕ}

end Claim32

section Shielded

variable {S : System 2 Label} {P : TypedPath 2 S.glue.interactionLaw}

variable {i j k : ℕ}

/-- A strictly left point is not in the closed right shore. -/
theorem not_closedRight_of_strictLeft (κ : TwoEndedCut) {p : Point}
    (h : κ.StrictLeft p) : ¬κ.ClosedRight p := by
  rintro (hon | hr)
  · exact h.1 hon
  · have hz : ∀ a : ZMod 2, a ≠ a + 1 := by decide
    exact hz _ (h.2.symm.trans hr.2)

end Shielded

section Claim34

variable {S : System 2 Label} {P : TypedPath 2 S.glue.interactionLaw} {i j k : ℕ}

/-- **Row 20 data.** The micro point at height `n` of the closed translated ray
`l^k + P_j P_i` (start `shieldBase`, direction north). -/
def shieldRayPt {law : Model.InteractionLaw (GluePort Label)} (P : TypedPath 2 law)
    (i j k n : ℕ) : Point :=
  ((shieldBase P i j k).1, (shieldBase P i j k).2 + n)

/-- **Row 20 — Claim 3.4** (mrw. 859–901, S38).  On the translated ray `l^k + P_j P_i` a point
is in the workspace `C` iff it is on `c`, and only the start point can be on `c`:
`(l^k + P_jP_i) ∩ C = (l^k + P_jP_i) ∩ c ⊆ {l^k(0) + P_jP_i}`.  Every point above the start is
strictly left of `c`. -/
theorem IsShield.claim34 (h : IsShield S P i j k) (n : ℕ) :
    (h.cut.ClosedRight (shieldRayPt P i j k n) ↔ h.cut.OnCut (shieldRayPt P i j k n)) ∧
      (h.cut.OnCut (shieldRayPt P i j k n) → n = 0) ∧
      (1 ≤ n → h.cut.StrictLeft (shieldRayPt P i j k n)) := by
  have hk := h.lt_len
  have hij := h.lt_ij
  have hjk := h.le_jk
  have hv := h.vector_east
  have hlenP : (positionPath P).vertices.length = P.nodes.length := positionPath_length P
  have VP : ∀ n, n < P.nodes.length → (positionPath P).vertexAt n = pathPos P n :=
    fun n hn => positionPath_vertexAt P hn
  have hkh : pathPos P (k + 1) 1 = pathPos P k 1 :=
    horizontal_of_visible (pathPos_adjacent P hk) (bond_mem P hk) h.vis_k.path
  have hkx : pathPos P (k + 1) 0 = pathPos P k 0 + 1 ∨ pathPos P (k + 1) 0 = pathPos P k 0 - 1 := by
    rcases adjacent_coords (pathPos_adjacent P hk) with ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ <;>
      omega
  have hb1 : (shieldBase P i j k).1 =
      2 * (pathPos P k 0 + pathPos P (k + 1) 0) + 4 * (pathPos P i 0 - pathPos P j 0) := rfl
  have hb2 : (shieldBase P i j k).2 =
      2 * (pathPos P k 1 + pathPos P (k + 1) 1) + 4 * (pathPos P i 1 - pathPos P j 1) := rfl
  have hr1 : ∀ n, (shieldRayPt P i j k n).1 = (shieldBase P i j k).1 := fun _ => rfl
  have hr2 : ∀ n : ℕ, (shieldRayPt P i j k n).2 = (shieldBase P i j k).2 + n := fun _ => rfl
  -- the open translated ray is off the cut
  have offc : ∀ n : ℕ, 1 ≤ n → ¬h.cut.OnCut (shieldRayPt P i j k n) := by
    intro n hn hon
    have hray : OnOpenRay (shieldBase P i j k) north (shieldRayPt P i j k n) := by
      rw [onOpenRay_north_iff]; exact ⟨hr1 n, by rw [hr2]; omega⟩
    rcases glueCut_onCut hon with ⟨t, h1, h2, he⟩ | hr | hr
    · by_cases htk : t ≤ 4 * k
      · obtain ⟨c, l, hc, hl1, hl4, ht, hpt⟩ :=
          microWalk_pt_bond (positionPath P) (t := t) (by omega) (by omega)
        rw [VP c (by omega), VP (c + 1) (by omega)] at hpt
        apply h.clear c (by omega) (by omega) _ hray
        rw [← he, hpt]
        exact (segmentHits_iff (pathPos_adjacent P (by omega)) _).mpr ⟨l, hl4, rfl⟩
      · have hpt := microWalk_glue (positionPath P) (c := k) (by omega) (k := t - 4 * k) (by omega)
        rw [show 4 * k + (t - 4 * k) = t by omega, VP k (by omega), VP (k + 1) hk] at hpt
        have e1 := congrArg Prod.fst (he.symm.trans hpt)
        rw [hr1, hb1] at e1
        rcases segPt_cases (pathPos_adjacent P hk) with ⟨a0, a1, ea⟩ | ⟨a0, a1, ea⟩ |
            ⟨a0, a1, ea⟩ | ⟨a0, a1, ea⟩ <;> rw [ea] at e1 <;> dsimp only at e1 <;> omega
    · rw [onOpenRay_vert_iff, VP i (by omega), VP (i + 1) (by omega)] at hr
      obtain ⟨hx, hy⟩ := hr
      apply h.clear i le_rfl (by omega) (scale4Midpoint (pathPos P i) (pathPos P (i + 1)))
      · rw [onOpenRay_north_iff]
        refine ⟨by rw [← hx, hr1], ?_⟩
        have : AxisSign.negative.coefficient = -1 := rfl
        rw [this, hr2] at hy
        omega
      · exact hits_mid (pathPos_adjacent P (by omega))
    · rw [onOpenRay_vert_iff, VP k (by omega), VP (k + 1) hk] at hr
      have hx := hr.1
      rw [hr1, hb1] at hx
      simp only [scale4Midpoint] at hx
      omega
  -- strictly left above the start (G1.18 upward)
  have hX1 : h.cut.X1 = 2 * (pathPos P k 0 + pathPos P (k + 1) 0) := by
    have e : h.cut.core.pt h.cut.m =
        scale4Midpoint ((positionPath P).vertexAt k) ((positionPath P).vertexAt (k + 1)) :=
      glueCut_end
    rw [VP k (by omega), VP (k + 1) hk] at e
    unfold TwoEndedCut.X1
    rw [e]; rfl
  have up := h.cut.g1_18_up rfl rfl (shieldBase P i j k) 1 (Or.inr rfl)
    (fun n => shieldRayPt P i j k n) (fun _ => rfl) offc
  have left1 : ∀ n : ℕ, 1 ≤ n → h.cut.StrictLeft (shieldRayPt P i j k n) := by
    intro n hn
    exact ((up n hn).2.1).mpr (by rw [hX1, hb1]; omega)
  have hz : ∀ a : ZMod 2, a ≠ a + 1 := by decide
  -- the start point is on the cut or strictly left
  have base : h.cut.OnCut (shieldRayPt P i j k 0) ∨ h.cut.StrictLeft (shieldRayPt P i j k 0) := by
    by_cases hon : h.cut.OnCut (shieldRayPt P i j k 0)
    · exact Or.inl hon
    · right
      refine ⟨hon, ?_⟩
      rw [h.cut.g1_5.2.2 _ (shieldRayPt P i j k 1)
        (by unfold UnitStep; right; right; left; exact ⟨rfl, by rw [hr2, hr2]; push_cast; ring⟩)
        hon (offc 1 le_rfl)]
      exact (left1 1 le_rfl).2
  refine ⟨⟨?_, Or.inl⟩, fun hon => ?_, left1 n⟩
  · rintro (hon | hrt)
    · exact hon
    · exfalso
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · rcases base with hon | hl
        · exact hrt.1 hon
        · exact hz _ (hl.2.symm.trans hrt.2)
      · exact hz _ ((left1 n hn).2.symm.trans hrt.2)
  · by_contra hn
    exact offc n (by omega) hon

end Claim34

section RegionD

variable {S : System 2 Label} {P : TypedPath 2 S.glue.interactionLaw} {i j k : ℕ}

/-- **Row 31 — Definition 9** (mrw. 1286–1297).  The cut `d` of a shield: the reversed south
visibility ray `l^j`, the half bond `[l^j(0), P_{j+1}]`, `E[P_{j+1..k}]`, the half bond
`[P_k, l^k(0)]` and the north visibility ray `l^k`; on the carrier `TwoEndedCut` (G1.0) the
glue cut from glue `j` (south tail) to glue `k` (north tail).  The paper defines `d` under
`j < k` (after Claim 3.11); the carrier needs no such hypothesis (for `j = k` the core is the
single midpoint and the tails are opposite). -/
def IsShield.cutD (h : IsShield S P i j k) : TwoEndedCut :=
  glueCut (positionPath P) h.le_jk h.len_pos .negative .positive h.vis_j.lattice
    h.vis_k.lattice (fun _ => by decide)

/-- **Row 31 — the region `D`** (mrw. 1293–1295): the closed right shore of `d`. -/
def IsShield.regionD (h : IsShield S P i j k) : Set Point := {p | h.cutD.ClosedRight p}

theorem IsShield.mem_regionD (h : IsShield S P i j k) (p : Point) :
    p ∈ h.regionD ↔ h.cutD.ClosedRight p := Iff.rfl

end RegionD

end MRW20

end Tile


