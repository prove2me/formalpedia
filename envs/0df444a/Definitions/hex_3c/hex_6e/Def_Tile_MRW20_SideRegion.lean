-- Prove2me | Definitions.hex_3c.hex_6e.Def_Tile_MRW20_SideRegion
-- name    : Tile_MRW20_SideRegion
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-13T19:58:52.253148+00:00
-- url     : https://prove2.me/theorems/3c6e53e6-0565-4575-a14b-db11af634cfc
-- title:
--   Tile.MRW20.SideRegion
-- statement:
--   MRW20 Lemma 3.1, the restricted region `H_n`.
--
--   Definition layer of module `Tile.MRW20.SideRegion` from the Lean formalization of Meunier, Regnault and Woods, *The program-size complexity of self-assembled paths* (STOC 2020, arXiv:2002.04012), repository commit `6908db938`: the module's definitions, structures and instances, together with the lemmas those definitions depend on, copied verbatim. Project imports point at the sibling definition bundles; the remaining proofs of the module are in the theorem nodes of the MRW20 mission.
-- source:
--   https://github.com/xiangyazi24/tile/blob/6908db9385738a95b98fe98a5c1a4536b898e1aa/Tile/MRW20/SideRegion.lean

import Definitions.hex_4d.hex_f3.Def_Tile_MRW20_ShieldInduction

namespace Tile

namespace MRW20

open Geometry Geometry.Planar ATAM ATAM.Paths

variable {Label : Type*} [DecidableEq Label]

section OfFn

/-- The micro path `g 0, …, g L` (unit steps, injective on `[0, L]`). -/
def microPathOfFn (g : ℕ → Point) (L : ℕ) (hstep : ∀ n < L, UnitStep (g n) (g (n + 1)))
    (hinj : ∀ s t, s ≤ L → t ≤ L → g s = g t → s = t) : MicroPath where
  vertices := (List.range (L + 1)).map (fun n => Point.toPosition (g n))
  ne_nil := by simp
  chain := by
    rw [List.isChain_map, List.isChain_range_succ]
    intro n hn
    exact adjacent_toPosition (hstep n hn)
  nodup := by
    apply List.Nodup.map_on _ List.nodup_range
    intro x hx y hy hxy
    exact hinj x y (by have := List.mem_range.mp hx; omega)
      (by have := List.mem_range.mp hy; omega) (toPosition_injective hxy)

variable {g : ℕ → Point} {L : ℕ} {hstep : ∀ n < L, UnitStep (g n) (g (n + 1))}
  {hinj : ∀ s t, s ≤ L → t ≤ L → g s = g t → s = t}

theorem microPathOfFn_len : (microPathOfFn g L hstep hinj).len = L := by
  simp [MicroPath.len, microPathOfFn]

theorem microPathOfFn_pt {n : ℕ} (hn : n ≤ L) : (microPathOfFn g L hstep hinj).pt n = g n := by
  unfold MicroPath.pt
  rw [(microPathOfFn g L hstep hinj).vertexAt_eq (by simp [microPathOfFn]; omega)]
  simp only [microPathOfFn, List.getElem_map, List.getElem_range]
  exact ofPosition_toPosition _

end OfFn

section Emb

variable {law : Model.InteractionLaw (GluePort Label)}

theorem unitStep_add {p q : Point} (h : UnitStep p q) (w : Point) : UnitStep (p + w) (q + w) := by
  unfold UnitStep at *
  simp only [Prod.fst_add, Prod.snd_add]
  omega

theorem embPt_len (P : TypedPath 2 law) :
    (microWalk (positionPath P)).len = 4 * (P.nodes.length - 1) := by
  unfold MicroPath.len
  rw [microWalk_len, positionPath_length]

theorem embPt_step (P : TypedPath 2 law) {t : ℕ} (ht : t < 4 * (P.nodes.length - 1)) :
    UnitStep (embPt P t) (embPt P (t + 1)) :=
  MicroPath.pt_unitStep _ (by rw [embPt_len]; exact ht)

theorem embPt_inj (P : TypedPath 2 law) {t t' : ℕ} (ht : t ≤ 4 * (P.nodes.length - 1))
    (ht' : t' ≤ 4 * (P.nodes.length - 1)) (e : embPt P t = embPt P t') : t = t' :=
  MicroPath.pt_inj _ (by rw [embPt_len]; exact ht) (by rw [embPt_len]; exact ht') e

end Emb

section Shield

variable {S : System 2 Label} {P : TypedPath 2 S.glue.interactionLaw} {i j k : ℕ}

/-- Micro points `4i + 2 ≤ t ≤ 4k + 2` of `E[P]` are on the cut `c`. -/
theorem IsShield.onCut_embPt (h : IsShield S P i j k) {t : ℕ} (h1 : 4 * i + 2 ≤ t)
    (h2 : t ≤ 4 * k + 2) : h.cut.OnCut (embPt P t) :=
  ⟨_, h.cutPt_walk h1 h2⟩

/-- The end of the core of `c` is `l^k(0) = embPt (4k + 2)`. -/
theorem IsShield.cut_end (h : IsShield S P i j k) :
    embPt P (4 * k + 2) = (h.cut.X1, h.cut.y1) := by
  have hik := h.lt_ik
  have e := h.cutPt_walk (t := 4 * k + 2) (by omega) le_rfl
  rw [show 4 * k + 2 - (4 * i + 2) = h.cut.m by rw [h.cut_m]; omega,
    h.cut.cutPt_ray1 le_rfl] at e
  rw [show (embPt P (4 * k + 2)) = (microWalk (positionPath P)).pt (4 * k + 2) from rfl, ← e]
  simp

/-- Points above `l^k(0)` on its column are on the north tail of `c`. -/
theorem IsShield.onCut_north (h : IsShield S P i j k) {y : ℤ} (hy : h.cut.y1 < y) :
    h.cut.OnCut (h.cut.X1, y) := by
  refine ⟨h.cut.m + (y - h.cut.y1), ?_⟩
  rw [h.cut.cutPt_ray1 (by omega)]
  have hc : h.cut.d1.coefficient = 1 := rfl
  rw [hc]
  refine Prod.ext rfl ?_
  dsimp only
  ring

/-- `pos(P_u) + P_iP_j = pos(P_v)` at scale four. -/
theorem scale4_shift {u v : ℕ} (e : pathPos P v - pathPos P u = pathPos P j - pathPos P i) :
    scale4Position (pathPos P u) + shiftPt P i j 1 = scale4Position (pathPos P v) := by
  have e0 := congrFun e 0
  have e1 := congrFun e 1
  simp only [Pi.sub_apply] at e0 e1
  refine Prod.ext ?_ ?_ <;> simp only [scale4Position, shiftPt, Prod.fst_add, Prod.snd_add] <;>
    linarith

end Shield

section Core

variable {law : Model.InteractionLaw (GluePort Label)}

/-- **Row 36d data.** The core of `h_n`: `f + w` from the cutoff to `f 0 + w`, then
`E[P_{u..m}] + w` backwards to `P_u + w = P_v`, then `E[P_{v..k}]` and `[P_k, l^k(0)]`. -/
def sideFn (P : TypedPath 2 law) (i j k u m v : ℕ) (a : ℤ) (f : ℤ → Point) (n : ℕ) : Point :=
  if n ≤ (-a).toNat then f (a + n) + shiftPt P i j 1
  else if n ≤ (-a).toNat + 4 * (m - u) then embPt P (4 * m - (n - (-a).toNat)) + shiftPt P i j 1
  else embPt P (4 * v + (n - (-a).toNat - 4 * (m - u)))

/-- **Row 36d data.** The core length of `h_n`. -/
def sideLen (k u m v : ℕ) (a : ℤ) : ℕ := (-a).toNat + 4 * (m - u) + (4 * (k - v) + 2)

end Core

section State

variable {S : System 2 Label} {P : TypedPath 2 S.glue.interactionLaw} {i j k m₀ u m v s : ℕ}
  {a : ℤ} {f : ℤ → Point}

theorem OrdinaryState.toNat_cutoff {h : IsShield S P i j k}
    (hst : OrdinaryState h m₀ u m v s a f) : (((-a).toNat : ℕ) : ℤ) = -a :=
  Int.toNat_of_nonneg (by have := hst.shape.cutoff_nonpos; omega)

theorem OrdinaryState.sep1 {h : IsShield S P i j k} (hst : OrdinaryState h m₀ u m v s a f)
    {z : ℤ} (hz : z ≤ 0) : ¬h.cut.OnCut (f z + shiftPt P i j 1) := by
  have := (hst.sep 1 le_rfl).2 z hz
  rwa [Nat.cast_one] at this

theorem OrdinaryState.uv {h : IsShield S P i j k} (hst : OrdinaryState h m₀ u m v s a f) :
    scale4Position (pathPos P u) + shiftPt P i j 1 = scale4Position (pathPos P v) :=
  scale4_shift hst.contact.shift

theorem OrdinaryState.f0 {h : IsShield S P i j k} (hst : OrdinaryState h m₀ u m v s a f) :
    f 0 = embPt P (4 * m) := by
  have := hst.contact.mv
  have := hst.contact.hi
  have := h.lt_len
  rw [hst.shape.endpoint, embPt_tile P (by omega)]

theorem StateCurveShape.tail_pt {law : Model.InteractionLaw (GluePort Label)}
    {P : TypedPath 2 law} {i j k m₀ m s : ℕ} {a : ℤ} {f : ℤ → Point}
    (hs : StateCurveShape P i j k m₀ m s a f) (r : ℕ) : f (a - r) = ((f a).1, (f a).2 - r) := by
  have e1 := hs.tail r
  have e0 := hs.tail 0
  simp only [Nat.cast_zero, sub_zero] at e0
  rw [e1, e0]
  refine Prod.ext ?_ ?_
  · simp [domRayPt]
  · simp only [domRayPt, Prod.snd_add, Nat.cast_zero, sub_zero]; ring

theorem sideFn_R1 {n : ℕ} (hn : n ≤ (-a).toNat) :
    sideFn P i j k u m v a f n = f (a + n) + shiftPt P i j 1 := by
  unfold sideFn; rw [if_pos hn]

theorem sideFn_R2 {h : IsShield S P i j k} (hst : OrdinaryState h m₀ u m v s a f) {n : ℕ}
    (h1 : (-a).toNat ≤ n) (h2 : n ≤ (-a).toNat + 4 * (m - u)) :
    sideFn P i j k u m v a f n = embPt P (4 * m - (n - (-a).toNat)) + shiftPt P i j 1 := by
  unfold sideFn
  by_cases hA : n ≤ (-a).toNat
  · rw [if_pos hA]
    have hn : n = (-a).toNat := le_antisymm hA h1
    have ha := hst.toNat_cutoff
    rw [show a + (n : ℤ) = 0 by rw [hn]; omega, hst.f0, show n - (-a).toNat = 0 by omega,
      Nat.sub_zero]
  · rw [if_neg hA, if_pos h2]

theorem sideFn_R3 {h : IsShield S P i j k} (hst : OrdinaryState h m₀ u m v s a f) {n : ℕ}
    (h1 : (-a).toNat + 4 * (m - u) ≤ n) :
    sideFn P i j k u m v a f n = embPt P (4 * v + (n - (-a).toNat - 4 * (m - u))) := by
  have hk := h.lt_len
  have hum := hst.contact.um
  have hmv := hst.contact.mv
  have hvk := hst.contact.hi
  have hPv : embPt P (4 * v) = scale4Position (pathPos P v) := embPt_tile P (by omega)
  have hPu : embPt P (4 * u) = scale4Position (pathPos P u) := embPt_tile P (by omega)
  unfold sideFn
  by_cases hA : n ≤ (-a).toNat
  · rw [if_pos hA]
    have hn : n = (-a).toNat := by omega
    have hmu : m = u := by omega
    have ha := hst.toNat_cutoff
    rw [show n - (-a).toNat - 4 * (m - u) = 0 by omega, Nat.add_zero, hPv,
      show a + (n : ℤ) = 0 by rw [hn]; omega, hst.shape.endpoint, hmu, hst.uv]
  · rw [if_neg hA]
    by_cases hB : n ≤ (-a).toNat + 4 * (m - u)
    · rw [if_pos hB, show 4 * m - (n - (-a).toNat) = 4 * u by omega, hPu, hst.uv,
        show n - (-a).toNat - 4 * (m - u) = 0 by omega, Nat.add_zero, hPv]
    · rw [if_neg hB]

/-- **Row 36d, `h_n` is a curve** (mrw. 2028–2029): consecutive core points are unit steps. -/
theorem sideFn_step {h : IsShield S P i j k} (hst : OrdinaryState h m₀ u m v s a f) :
    ∀ n < sideLen k u m v a, UnitStep (sideFn P i j k u m v a f n)
      (sideFn P i j k u m v a f (n + 1)) := by
  intro n hn
  unfold sideLen at hn
  have hk := h.lt_len
  have hum := hst.contact.um
  have hmv := hst.contact.mv
  have hvk := hst.contact.hi
  have ha := hst.toNat_cutoff
  rcases lt_or_ge n (-a).toNat with h1 | h1
  · rw [sideFn_R1 h1.le, sideFn_R1 h1]
    apply unitStep_add
    have := hst.shape.step (a + n) (by omega)
    rwa [show a + ((n + 1 : ℕ) : ℤ) = a + n + 1 by push_cast; ring]
  rcases lt_or_ge n ((-a).toNat + 4 * (m - u)) with h2 | h2
  · rw [sideFn_R2 hst h1 h2.le, sideFn_R2 hst (by omega) h2]
    apply unitStep_add
    rw [show 4 * m - (n - (-a).toNat) = 4 * m - (n + 1 - (-a).toNat) + 1 by omega]
    exact (embPt_step P (by omega)).symm
  · rw [sideFn_R3 hst h2, sideFn_R3 hst (by omega),
      show 4 * v + (n + 1 - (-a).toNat - 4 * (m - u)) =
        4 * v + (n - (-a).toNat - 4 * (m - u)) + 1 by omega]
    exact embPt_step P (by omega)

/-- **Row 36d, `h_n` is simple** (mrw. 2035–2047). -/
theorem sideFn_inj {h : IsShield S P i j k} (hst : OrdinaryState h m₀ u m v s a f) :
    ∀ s' t', s' ≤ sideLen k u m v a → t' ≤ sideLen k u m v a →
      sideFn P i j k u m v a f s' = sideFn P i j k u m v a f t' → s' = t' := by
  have hk := h.lt_len
  have hlo := hst.contact.lo
  have hum := hst.contact.um
  have hmv := hst.contact.mv
  have hvk := hst.contact.hi
  have ha := hst.toNat_cutoff
  have hEinj : ∀ {t t' : ℕ}, t ≤ 4 * k + 2 → t' ≤ 4 * k + 2 → embPt P t = embPt P t' →
      t = t' := fun _ _ e => embPt_inj P (by omega) (by omega) e
  -- the strict version
  have key : ∀ s' t', s' < t' → t' ≤ sideLen k u m v a →
      sideFn P i j k u m v a f s' ≠ sideFn P i j k u m v a f t' := by
    intro s' t' hst' ht' e
    unfold sideLen at ht'
    rcases le_or_gt s' (-a).toNat with hs1 | hs1
    · rw [sideFn_R1 hs1] at e
      rcases le_or_gt t' (-a).toNat with ht1 | ht1
      · rw [sideFn_R1 ht1] at e
        have := hst.shape.simple _ _ (by omega) (by omega) (add_right_cancel e)
        omega
      rcases le_or_gt t' ((-a).toNat + 4 * (m - u)) with ht2 | ht2
      · rw [sideFn_R2 hst ht1.le ht2] at e
        have e' := add_right_cancel e
        have hon : h.cut.OnCut (f (a + s')) := by
          rw [e']; exact h.onCut_embPt (by omega) (by omega)
        have hz := ((hst.inC _ (by omega)).2.mp hon)
        rw [hz, hst.f0] at e'
        have := hEinj (by omega) (by omega) e'
        omega
      · rw [sideFn_R3 hst ht2.le] at e
        exact hst.sep1 (by omega) (e ▸ h.onCut_embPt (by omega) (by omega))
    rcases le_or_gt s' ((-a).toNat + 4 * (m - u)) with hs2 | hs2
    · rw [sideFn_R2 hst hs1.le hs2] at e
      rcases le_or_gt t' ((-a).toNat + 4 * (m - u)) with ht2 | ht2
      · rw [sideFn_R2 hst (by omega) ht2] at e
        have := hEinj (by omega) (by omega) (add_right_cancel e)
        omega
      · rw [sideFn_R3 hst ht2.le] at e
        have hx := hst.contact.cut_once _ ⟨_, by omega, by omega, rfl⟩
          (e ▸ h.onCut_embPt (by omega) (by omega))
        rw [e, ← embPt_tile P (by omega)] at hx
        have := hEinj (by omega) (by omega) hx
        omega
    · rw [sideFn_R3 hst hs2.le, sideFn_R3 hst (by omega)] at e
      have := hEinj (by omega) (by omega) e
      omega
  intro s' t' hs ht e
  rcases lt_trichotomy s' t' with hlt | heq | hgt
  · exact absurd e (key _ _ hlt ht)
  · exact heq
  · exact absurd e.symm (key _ _ hgt hs)

/-- **Row 36d, start clearance**: the core of `h_n` has no point below its start on the start
column — such a point would be on the tail of `f + w`. -/
theorem sideFn_start_clear {h : IsShield S P i j k} (hst : OrdinaryState h m₀ u m v s a f) :
    ∀ n ≤ sideLen k u m v a, (sideFn P i j k u m v a f n).1 = (sideFn P i j k u m v a f 0).1 →
      (sideFn P i j k u m v a f 0).2 ≤ (sideFn P i j k u m v a f n).2 := by
  intro n hn hx
  unfold sideLen at hn
  have hk := h.lt_len
  have hlo := hst.contact.lo
  have hum := hst.contact.um
  have hmv := hst.contact.mv
  have hvk := hst.contact.hi
  have ha := hst.toNat_cutoff
  have hcut := hst.shape.cutoff_nonpos
  by_contra hy
  push_neg at hy
  have h0 : sideFn P i j k u m v a f 0 = f a + shiftPt P i j 1 := by
    rw [sideFn_R1 (Nat.zero_le _)]; simp
  set r : ℕ := ((sideFn P i j k u m v a f 0).2 - (sideFn P i j k u m v a f n).2).toNat with hr
  have hr1 : 1 ≤ r := by omega
  -- the point is `f (a − r) + w`
  have htail : f (a - r) = ((f a).1, (f a).2 - r) := by
    have e1 := hst.shape.tail r
    have e0 := hst.shape.tail 0
    simp only [Nat.cast_zero, sub_zero] at e0
    rw [e1, e0]
    refine Prod.ext ?_ ?_
    · simp [domRayPt]
    · simp only [domRayPt, Prod.snd_add, Nat.cast_zero, sub_zero]; ring
  have hpt : sideFn P i j k u m v a f n = f (a - r) + shiftPt P i j 1 := by
    rw [htail]
    refine Prod.ext ?_ ?_
    · rw [hx, h0]; simp
    · rw [h0] at hr hy
      simp only [Prod.snd_add, Prod.fst_add] at hr hy ⊢
      omega
  rcases le_or_gt n (-a).toNat with h1 | h1
  · rw [sideFn_R1 h1] at hpt
    have := hst.shape.simple _ _ (by omega) (by omega) (add_right_cancel hpt)
    omega
  rcases le_or_gt n ((-a).toNat + 4 * (m - u)) with h2 | h2
  · rw [sideFn_R2 hst h1.le h2] at hpt
    have e' := add_right_cancel hpt
    have hon : h.cut.OnCut (f (a - r)) := by
      rw [← e']; exact h.onCut_embPt (by omega) (by omega)
    have := (hst.inC _ (by omega)).2.mp hon
    omega
  · rw [sideFn_R3 hst h2.le] at hpt
    exact hst.sep1 (by omega) (hpt ▸ h.onCut_embPt (by omega) (by omega))

/-- **Row 36d, end clearance**: no core point of `h_n` lies above `l^k(0)` on its column —
such a point is on `l^k ⊆ c`. -/
theorem sideFn_end_clear {h : IsShield S P i j k} (hst : OrdinaryState h m₀ u m v s a f) :
    ∀ n ≤ sideLen k u m v a,
      (sideFn P i j k u m v a f n).1 = (sideFn P i j k u m v a f (sideLen k u m v a)).1 →
      (sideFn P i j k u m v a f n).2 ≤ (sideFn P i j k u m v a f (sideLen k u m v a)).2 := by
  intro n hn hx
  have hk := h.lt_len
  have hlo := hst.contact.lo
  have hum := hst.contact.um
  have hmv := hst.contact.mv
  have hvk := hst.contact.hi
  have ha := hst.toNat_cutoff
  have hik := h.lt_ik
  have hL : sideFn P i j k u m v a f (sideLen k u m v a) = (h.cut.X1, h.cut.y1) := by
    rw [sideFn_R3 hst (by unfold sideLen; omega), ← h.cut_end]
    congr 1
    unfold sideLen
    omega
  rw [hL] at hx ⊢
  by_contra hy
  push_neg at hy
  have hon : h.cut.OnCut (sideFn P i j k u m v a f n) := by
    have : sideFn P i j k u m v a f n = (h.cut.X1, (sideFn P i j k u m v a f n).2) :=
      Prod.ext hx rfl
    rw [this]
    exact h.onCut_north hy
  unfold sideLen at hn
  rcases le_or_gt n (-a).toNat with h1 | h1
  · rw [sideFn_R1 h1] at hon
    exact hst.sep1 (by omega) hon
  rcases le_or_gt n ((-a).toNat + 4 * (m - u)) with h2 | h2
  · have e := sideFn_R2 hst h1.le h2
    have hv := hst.contact.cut_once _ ⟨_, by omega, by omega, e⟩ hon
    rw [hv] at hx
    have hX1 : h.cut.X1 = 2 * (pathPos P k 0 + pathPos P (k + 1) 0) := by
      have e1 : (embPt P (4 * k + 2)).1 = h.cut.X1 := by rw [h.cut_end]
      rw [← e1, embPt_bond P (c := k) hk (l := 2) (by norm_num)]
      rcases segPt_cases (pathPos_adjacent P hk) with ⟨e0, -, eq⟩ | ⟨e0, -, eq⟩ |
          ⟨e0, -, eq⟩ | ⟨e0, -, eq⟩ <;> rw [eq] <;> dsimp only <;> push_cast <;> omega
    have hc := h.mid_k_col
    simp only [scale4Position] at hx
    omega
  · rw [sideFn_R3 hst h2.le] at hon hy hx
    -- a core point of `c` cannot be a north-tail point of `c`
    have e := h.cutPt_walk (t := 4 * v + (n - (-a).toNat - 4 * (m - u))) (by omega) (by omega)
    obtain ⟨r, hr⟩ := hon
    have hcore := h.cut.cutPt_ray1 (k := h.cut.m + ((embPt P (4 * v + (n - (-a).toNat -
      4 * (m - u)))).2 - h.cut.y1)) (by omega)
    have hd : h.cut.d1.coefficient = 1 := rfl
    have hq : h.cut.cutPt (h.cut.m + ((embPt P (4 * v + (n - (-a).toNat - 4 * (m - u)))).2 -
        h.cut.y1)) = embPt P (4 * v + (n - (-a).toNat - 4 * (m - u))) := by
      rw [hcore, hd]
      refine Prod.ext ?_ ?_
      · simp only at hx ⊢; exact hx.symm
      · dsimp only; ring
    have := h.cut.cutPt_injective (e.trans hq.symm)
    rw [h.cut_m] at this
    omega

end State

section Cut

variable {S : System 2 Label} {P : TypedPath 2 S.glue.interactionLaw} {i j k m₀ u m v s : ℕ}
  {a : ℤ} {f : ℤ → Point}

/-- **Row 36d — the cut `h_n`** (mrw. 2016–2047): core `sideFn`, south tail
`L_{m₀} + (s+1)·P_iP_j` (the tail of `f + P_iP_j`), north tail `l^k`. -/
def IsShield.sideCut (h : IsShield S P i j k) (hst : OrdinaryState h m₀ u m v s a f) :
    TwoEndedCut where
  core := microPathOfFn (sideFn P i j k u m v a f) (sideLen k u m v a) (sideFn_step hst)
    (sideFn_inj hst)
  d0 := .negative
  d1 := .positive
  start_clear := by
    intro n hn hx
    rw [microPathOfFn_len] at hn
    rw [microPathOfFn_pt hn, microPathOfFn_pt (Nat.zero_le _)] at hx ⊢
    have := sideFn_start_clear hst n hn hx
    have hc : AxisSign.negative.coefficient = -1 := rfl
    rw [hc]; linarith
  end_clear := by
    intro n hn hx
    rw [microPathOfFn_len] at hn hx ⊢
    rw [microPathOfFn_pt hn, microPathOfFn_pt le_rfl] at hx ⊢
    have := sideFn_end_clear hst n hn hx
    have hc : AxisSign.positive.coefficient = 1 := rfl
    rw [hc]; linarith
  nondegenerate := fun _ => by decide

end Cut

end MRW20

end Tile


