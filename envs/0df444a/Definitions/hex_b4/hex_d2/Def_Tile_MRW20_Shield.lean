-- Prove2me | Definitions.hex_b4.hex_d2.Def_Tile_MRW20_Shield
-- name    : Tile_MRW20_Shield
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-13T19:41:50.80455+00:00
-- url     : https://prove2.me/theorems/b4d2173e-0e13-4cb3-886f-c6bf8736f8ef
-- title:
--   Tile.MRW20.Shield
-- statement:
--   MRW20 shields, the cut `c` and the workspace `C`.
--
--   Definition layer of module `Tile.MRW20.Shield` from the Lean formalization of Meunier, Regnault and Woods, *The program-size complexity of self-assembled paths* (STOC 2020, arXiv:2002.04012), repository commit `6908db938`: the module's definitions, structures and instances, together with the lemmas those definitions depend on, copied verbatim. Project imports point at the sibling definition bundles; the remaining proofs of the module are in the theorem nodes of the MRW20 mission.
-- source:
--   https://github.com/xiangyazi24/tile/blob/6908db9385738a95b98fe98a5c1a4536b898e1aa/Tile/MRW20/Shield.lean

import Definitions.hex_17.hex_b3.Def_Tile_MRW20_Visibility

namespace Tile

namespace MRW20

open Geometry Geometry.Planar ATAM ATAM.Paths

variable {Label : Type*} [DecidableEq Label]

/-- **Row 14 (Def. 7(3) data).** The start point `l^k(0) + P_j P_i` of the translated north ray
of glue `k`, at scale four: the midpoint of glue `k` moved by `4 (P_i − P_j)`. -/
def shieldBase {law : Model.InteractionLaw (GluePort Label)} (P : TypedPath 2 law)
    (i j k : ℕ) : Point :=
  glueMid P k + (4 * (pathPos P i 0 - pathPos P j 0), 4 * (pathPos P i 1 - pathPos P j 1))

/-- **Row 14 — Definition 7** (mrw. 680–698, repaired visibility, `j = k` allowed).  The
triple `(i, j, k)` is a shield for `P` when `0 ≤ i < j ≤ k < |P| − 1` and
1. `glue(P_i P_{i+1})` and `glue(P_j P_{j+1})` point east, carry the same glue (the east ports
   of `P_i` and `P_j` agree) and are visible from the south (against `O(P,σ)`);
2. `glue(P_k P_{k+1})` is visible from the north;
3. `E[P_{i..k}] ∩ (l^k + P_j P_i) ⊆ {l^k(0) + P_j P_i}`: no bond `P_a P_{a+1}` with
   `i ≤ a < k` meets the open translated ray.  (The ray lies on a half-integer column, so it
   meets `E[P]` only at micro points; the base point itself is allowed.)
`x(P_i P_j) > 0` is not a field: it is the theorem `IsShield.vector_east` (row 14a). -/
structure IsShield (S : System 2 Label) (P : TypedPath 2 S.glue.interactionLaw) (i j k : ℕ) :
    Prop where
  lt_ij : i < j
  le_jk : j ≤ k
  lt_len : k + 1 < P.nodes.length
  east_i : GluePoints P i east
  east_j : GluePoints P j east
  same_glue : (pathNode P i).2 east = (pathNode P j).2 east
  vis_i : GlueVisible S P i south
  vis_j : GlueVisible S P j south
  vis_k : GlueVisible S P k north
  clear : ∀ a, i ≤ a → a < k → ∀ x, OnOpenRay (shieldBase P i j k) north x →
    ¬SegmentHits (pathPos P a, pathPos P (a + 1)) x

namespace IsShield

variable {S : System 2 Label} {P : TypedPath 2 S.glue.interactionLaw} {i j k : ℕ}

theorem lt_ik (h : IsShield S P i j k) : i < k := lt_of_lt_of_le h.lt_ij h.le_jk

theorem len_pos (h : IsShield S P i j k) : k + 1 < (positionPath P).vertices.length := by
  rw [positionPath_length]; exact h.lt_len

/-- **Row 15 — the cut `c` of Definition 8** (mrw. 699–705): the reversed south visibility ray
`l^i`, the half bond `[l^i(0), P_{i+1}]`, `E[P_{i+1..k}]`, the half bond `[P_k, l^k(0)]` and the
north visibility ray `l^k`.  On the carrier `TwoEndedCut` (G1.0) its core is the micro walk of
`P` between the midpoints of glues `i` and `k`, `d0 = south`, `d1 = north`. -/
def cut (h : IsShield S P i j k) : TwoEndedCut :=
  glueCut (positionPath P) h.lt_ik.le h.len_pos .negative .positive h.vis_i.lattice
    h.vis_k.lattice (fun _ => by decide)

/-- **Row 15 — the workspace `C` of Definition 8** (mrw. 705–711): the closed right shore of
the cut `c` (the cut included). -/
def workspace (h : IsShield S P i j k) : Set Point := {p | h.cut.ClosedRight p}

theorem mem_workspace (h : IsShield S P i j k) (p : Point) :
    p ∈ h.workspace ↔ h.cut.ClosedRight p := Iff.rfl

end IsShield

section Prefix

variable {law : Model.InteractionLaw (GluePort Label)}

/-- The bonds of a prefix are bonds of the path. -/
theorem bonds_take (P : TypedPath 2 law) {m : ℕ} (hm : 0 < m) :
    ∀ s ∈ (positionPath (P.take m hm)).bonds, s ∈ (positionPath P).bonds := by
  intro s hs
  obtain ⟨a, ha, rfl⟩ := (positionPath (P.take m hm)).mem_bonds_iff.mp hs
  have hlen : (positionPath (P.take m hm)).vertices.length ≤ (positionPath P).vertices.length := by
    rw [positionPath_length, positionPath_length]; simp
  refine (positionPath P).mem_bonds_iff.mpr ⟨a, by omega, ?_⟩
  simp [positionPath]

end Prefix

section PrefixSystem

variable {S : System 2 Label}

/-- The repaired obstacle set of a prefix is contained in that of the path (same head, same
seed, fewer bonds). -/
theorem obstacles_take (P : TypedPath 2 S.glue.interactionLaw) {m : ℕ} (hm : 0 < m) :
    obstacles S (P.take m hm) ⊆ obstacles S P := by
  rintro s ((hs | hs) | hs)
  · exact Or.inl (Or.inl (bonds_take P hm s hs))
  · exact Or.inl (Or.inr hs)
  · refine Or.inr ⟨?_, hs.2.1, hs.2.2⟩
    rw [hs.1, TypedPath.take_head]

/-- Visibility of a glue of the prefix follows from its visibility in the path. -/
theorem GlueVisible.take {P : TypedPath 2 S.glue.interactionLaw} {a : ℕ} {e : Direction 2}
    (h : GlueVisible S P a e) {m : ℕ} (hm : 0 < m) (ham : a + 1 < m) :
    GlueVisible S (P.take m hm) a e := by
  have h1 := h.1
  refine ⟨by simp; omega, ?_⟩
  rw [pathPos_take P hm (n := a) (by omega) (by omega), pathPos_take P hm ham h1]
  exact visibleFrom_mono (obstacles_take P hm) h.2

theorem GluePoints.take {P : TypedPath 2 S.glue.interactionLaw} {a : ℕ} {e : Direction 2}
    (h : GluePoints P a e) {m : ℕ} (hm : 0 < m) (ham : a + 1 < m) :
    GluePoints (P.take m hm) a e := by
  have h1 := h.1
  refine ⟨by simp; omega, ?_⟩
  rw [pathPos_take P hm (n := a) (by omega) (by omega), pathPos_take P hm ham h1]
  exact h.2

/-- **Row 17 (mrw. 724–751), shield part.**  A shield `(i, j, k)` of `P` is a shield of the prefix
`P_{0..k+1}` (`k + 2` nodes), whose last glue is glue `k`. -/
theorem IsShield.take {P : TypedPath 2 S.glue.interactionLaw} {i j k : ℕ}
    (h : IsShield S P i j k) : IsShield S (P.take (k + 2) (by omega)) i j k := by
  have hk := h.lt_len
  have hij := h.lt_ij
  have hjk := h.le_jk
  have pos : ∀ n, n < k + 2 → pathPos (P.take (k + 2) (by omega)) n = pathPos P n :=
    fun n hn => pathPos_take P _ hn (by omega)
  have hbase : shieldBase (P.take (k + 2) (by omega)) i j k = shieldBase P i j k := by
    unfold shieldBase glueMid
    rw [pos i (by omega), pos j (by omega), pos k (by omega), pos (k + 1) (by omega)]
  refine
    { lt_ij := hij
      le_jk := hjk
      lt_len := by simp; omega
      east_i := h.east_i.take _ (by omega)
      east_j := h.east_j.take _ (by omega)
      same_glue := by
        rw [pathNode_take P _ (by omega) (by omega), pathNode_take P _ (by omega) (by omega)]
        exact h.same_glue
      vis_i := h.vis_i.take _ (by omega)
      vis_j := h.vis_j.take _ (by omega)
      vis_k := h.vis_k.take _ (by omega)
      clear := ?_ }
  intro a hia hak x hx
  rw [hbase] at hx
  rw [pos a (by omega), pos (a + 1) (by omega)]
  exact h.clear a hia hak x hx

/-- The prefix `P_{0..k+1}` has its last glue at index `k`. -/
theorem take_last_glue (P : TypedPath 2 S.glue.interactionLaw) {k : ℕ}
    (hk : k + 1 < P.nodes.length) : (P.take (k + 2) (by omega)).nodes.length - 2 = k := by
  simp; omega

end PrefixSystem

/-- **Row 14a** (mrw. 695–697; S05: the printed reason "since P is simple" is replaced by the
column fact `south_visible_column_ne`).  For a shield `(i, j, k)`, `x_{P_i} < x_{P_j}`: if
`x_{P_j} < x_{P_i}`, Lemma 2.3 on the prefix `P_{0..k+1}` (last glue `k`, north-visible) with the
east glue `j` gives `j < i`; if `x_{P_j} = x_{P_i}`, the two east glues share a glue column and
are both south-visible, so they are the same glue. -/
theorem IsShield.vector_east {S : System 2 Label} {P : TypedPath 2 S.glue.interactionLaw}
    {i j k : ℕ} (h : IsShield S P i j k) : pathPos P i 0 < pathPos P j 0 := by
  have hk := h.lt_len
  have hij := h.lt_ij
  have hjk := h.le_jk
  have hQ := h.take
  have hei := (gluePoints_east_iff P i).mp h.east_i
  have hej := (gluePoints_east_iff P j).mp h.east_j
  rcases lt_trichotomy (pathPos P i 0) (pathPos P j 0) with hlt | heq | hgt
  · exact hlt
  · exfalso
    have col := south_visible_column_ne (positionPath P) (a := i) (b := j)
      (by rw [positionPath_length]; omega) (by rw [positionPath_length]; omega)
      h.vis_i.lattice h.vis_j.lattice
    rw [positionPath_vertexAt P (by omega), positionPath_vertexAt P (by omega),
      positionPath_vertexAt P (by omega), positionPath_vertexAt P (by omega)] at col
    have := col (by simp only [scale4Midpoint]; omega)
    omega
  · exfalso
    have hlast : GlueVisible S (P.take (k + 2) (by omega))
        ((P.take (k + 2) (by omega)).nodes.length - 2) north := by
      rw [take_last_glue P hk]; exact hQ.vis_k
    have hx : pathPos (P.take (k + 2) (by omega)) j 0 < pathPos (P.take (k + 2) (by omega)) i 0 := by
      rw [pathPos_take P _ (by omega) (by omega), pathPos_take P _ (by omega) (by omega)]
      exact hgt
    have := (lemma23_east S (P.take (k + 2) (by omega)) hlast hQ.vis_j hQ.vis_i hQ.east_j hx).1
    omega

end MRW20

end Tile


