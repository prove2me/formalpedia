-- Prove2me | solution 1 for MRW20.lemma_3_1_full
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-14T01:49:29.256283+00:00
-- url     : https://prove2.me/submissions/d85b97ee-fb4f-4c13-8c89-04dbf4e7ee7a

import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Algebra.Group.Pi.Basic
import Definitions.hex_a8.hex_ba.Def_Tile_Geometry_Position
import Definitions.hex_5a.hex_bb.Def_Tile_Geometry_Direction
import Definitions.hex_69.hex_ea.Def_Tile_Geometry_Grid
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Definitions.hex_34.hex_7a.Def_Tile_Geometry_Planar_Lattice
import Definitions.hex_d8.hex_8c.Def_Tile_Geometry_Planar_Turn
import Mathlib.Combinatorics.SimpleGraph.Walk.Decomp
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.IntervalCases
import Definitions.hex_cd.hex_a9.Def_Tile_Geometry_Planar_CycleParity
import Definitions.hex_38.hex_3f.Def_Tile_Geometry_LatticePath
import Definitions.hex_5f.hex_e8.Def_Tile_Geometry_Planar_Visibility
import Definitions.hex_ef.hex_4a.Def_Tile_Geometry_Planar_Polygon
import Mathlib.Algebra.BigOperators.Intervals
import Definitions.hex_e4.hex_1a.Def_Tile_Geometry_Planar_TwoEndedCut
import Definitions.hex_55.hex_a7.Def_Tile_Geometry_Planar_TwoEndedCutSides
import Definitions.hex_ae.hex_60.Def_Tile_Geometry_Planar_TwoEndedCutContact
import Definitions.hex_1b.hex_24.Def_Tile_ATAM_Sequence
import Definitions.hex_9d.hex_d0.Def_Tile_ATAM_FiniteRun
import Definitions.hex_19.hex_b8.Def_Tile_ATAM_Replay
import Definitions.hex_a4.hex_e4.Def_Tile_ATAM_Paths_Typed
import Definitions.hex_79.hex_a1.Def_Tile_ATAM_SingletonRoot
import Definitions.hex_a3.hex_ca.Def_Tile_ATAM_Paths_Anchored
import Definitions.hex_2f.hex_e3.Def_Tile_ATAM_Paths_Pump
import Mathlib.Tactic.NormNum
import Definitions.hex_80.hex_0d.Def_Tile_ATAM_Paths_PumpCertificate
import Definitions.hex_12.hex_81.Def_Tile_ATAM_Paths_Compatible
import Definitions.hex_53.hex_33.Def_Tile_MRW20_Definitions
import Definitions.hex_71.hex_24.Def_Tile_ATAM_Paths_Priority
import Definitions.hex_80.hex_10.Def_Tile_Geometry_Planar_Embedding
import Definitions.hex_17.hex_b3.Def_Tile_MRW20_Visibility
import Definitions.hex_b4.hex_d2.Def_Tile_MRW20_Shield
import Definitions.hex_5a.hex_36.Def_Tile_MRW20_Route_Selector
import Definitions.hex_a4.hex_38.Def_Tile_MRW20_Route_Candidate
import Definitions.hex_c5.hex_76.Def_Tile_MRW20_Workspace
import Definitions.hex_3b.hex_43.Def_Tile_MRW20_Route_ContactCut
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Definitions.hex_1a.hex_6c.Def_Tile_MRW20_Dominant
import Definitions.hex_3f.hex_c5.Def_Tile_MRW20_Route_Contacts
import Definitions.hex_55.hex_02.Def_Tile_MRW20_RegionD
import Definitions.hex_c3.hex_fc.Def_Tile_MRW20_RouteRegion
import Definitions.hex_4d.hex_f3.Def_Tile_MRW20_ShieldInduction
import Definitions.hex_8c.hex_95.Def_Tile_MRW20_TwoWay
import Definitions.hex_3c.hex_6e.Def_Tile_MRW20_SideRegion
import Definitions.hex_b5.hex_fc.Def_Tile_MRW20_Init
import Definitions.hex_04.hex_f7.Def_Tile_MRW20_Confinement
import Definitions.hex_80.hex_c3.Def_Tile_MRW20_CaseB
import Definitions.hex_0f.hex_fa.Def_Tile_MRW20_ClaimR
import Definitions.hex_08.hex_bc.Def_Tile_MRW20_Special
import Definitions.hex_63.hex_87.Def_Tile_MRW20_Sides
import Definitions.hex_78.hex_d1.Def_Tile_MRW20_ShieldLemmaProof
import Definitions.hex_9f.hex_05.Def_Tile_MRW20_ResetCut
import Definitions.hex_60.hex_fb.Def_Tile_MRW20_CaseBReset
import Definitions.hex_2b.hex_c6.Def_Tile_MRW20_ShieldConflict
import Definitions.hex_7b.hex_2a.Def_Tile_MRW20_ResetClaimR
import Definitions.hex_79.hex_2d.Def_Tile_MRW20_ShieldLemmaFull
import Definitions.hex_8a.hex_66.Def_Tile_ATAM_System
import Definitions.hex_b5.hex_db.Def_Tile_ATAM_Glue
import Theorems.hex_7d.hex_fd.Thm_MRW20_claim_3_13
import Theorems.hex_9f.hex_6b.Thm_MRW20_shield_reset

set_option autoImplicit false
set_option relaxedAutoImplicit false

-- source: Tile.Geometry.Position
section

namespace Tile

namespace Geometry

/-- Successive translations add their displacement vectors. -/
theorem Position.translate_translate {d : ℕ} (u v p : Position d) :
    Position.translate u (Position.translate v p) =
      Position.translate (u + v) p := by
  ext i
  exact (add_assoc (u i) (v i) (p i)).symm

/-- Lattice translations commute because displacement addition is commutative. -/
theorem Position.translate_commute {d : ℕ} (u v p : Position d) :
    Position.translate u (Position.translate v p) =
      Position.translate v (Position.translate u p) := by
  ext i
  simp only [Position.translate_apply]
  ac_rfl

end Geometry

end Tile



end

-- source: Tile.Geometry.Grid
section

namespace Tile

namespace Geometry

namespace Adjacent

/-- The existential witness in `Adjacent` is unique, even though keeping it
existential is the most convenient primitive interface. -/
theorem existsUnique_direction {d : ℕ} {p q : Position d}
    (h : Adjacent p q) :
    ∃! e : Direction d, q = Position.translate e.step p := by
  rcases h with ⟨e, he⟩
  exact ⟨e, he, fun f hf => direction_unique hf he⟩

end Adjacent

end Geometry

end Tile



end

-- source: Tile.Geometry.Planar.Lattice
section

namespace Tile

namespace Geometry

namespace Planar

namespace Point

end Point

namespace UnitStep

end UnitStep

theorem scale4Position_injective : Function.Injective scale4Position := by
  intro p q h
  apply Point.ofPosition_injective
  simp only [scale4Position, Prod.mk.injEq] at h
  simp only [Point.ofPosition, Prod.mk.injEq]
  omega

end Planar

end Geometry

end Tile



end

-- source: Tile.Geometry.Planar.Turn
section

namespace Tile

namespace Geometry

namespace Planar

theorem turnRight_east : turnRight east = south := by decide

theorem turnRight_north : turnRight north = east := by decide

theorem turnRight_west : turnRight west = north := by decide

theorem turnRight_south : turnRight south = west := by decide

end Planar

end Geometry

end Tile



end

-- source: Tile.Geometry.Planar.CycleParity
section

namespace Tile

namespace Geometry

namespace Planar

open Finset

namespace UnitEdge

/-- Every unit step runs along some unit edge. -/
theorem exists_traverses {p q : Point} (h : UnitStep p q) : ∃ e : UnitEdge, e.Traverses p q := by
  obtain ⟨x, y⟩ := p
  obtain ⟨x', y'⟩ := q
  simp only [UnitStep] at h
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact ⟨horizontal (x, y), Or.inl ⟨rfl, by simp [tip, h1, h2]⟩⟩
  · exact ⟨horizontal (x', y'), Or.inr ⟨by simp [tip, h1, h2], rfl⟩⟩
  · exact ⟨vertical (x, y), Or.inl ⟨rfl, by simp [tip, h1, h2]⟩⟩
  · exact ⟨vertical (x', y'), Or.inr ⟨by simp [tip, h1, h2], rfl⟩⟩

end UnitEdge

namespace ClosedWalk

variable (w : ClosedWalk)

end ClosedWalk

section CellValues

variable (a b : ℤ)

end CellValues

namespace ClosedWalk

variable (w : ClosedWalk)

end ClosedWalk

end Planar

end Geometry

end Tile



end

-- source: Tile.Geometry.Planar.Visibility
section

namespace Tile

namespace Geometry

namespace Planar

theorem stepVector_east : stepVector east = (1, 0) := by
  simp [stepVector, east, Point.ofPosition, Direction.step, AxisSign.coefficient]

theorem stepVector_west : stepVector west = (-1, 0) := by
  simp [stepVector, west, Point.ofPosition, Direction.step, AxisSign.coefficient]

theorem stepVector_north : stepVector north = (0, 1) := by
  simp [stepVector, north, Point.ofPosition, Direction.step, AxisSign.coefficient]

theorem stepVector_south : stepVector south = (0, -1) := by
  simp [stepVector, south, Point.ofPosition, Direction.step, AxisSign.coefficient]

end Planar

end Geometry

end Tile



end

-- source: Tile.Geometry.Planar.TwoEndedCut
section

namespace Tile

namespace Geometry

namespace Planar

namespace MicroPath

variable (P : MicroPath)

end MicroPath

namespace ClosedWalk

end ClosedWalk

namespace TwoEndedCut

variable (κ : TwoEndedCut)

end TwoEndedCut

section Closing

variable {B : Box} {c0 c1 X0 X1 t0 t1 Xe : ℤ}

end Closing

namespace TwoEndedCut

variable (κ : TwoEndedCut) (B : Box)

variable {κ B}

theorem leftCell_swap {p q : Point} (h : UnitStep p q) : leftCell q p = rightCell p q := by
  unfold leftCell rightCell
  simp only [UnitStep] at h
  split_ifs <;> first | omega | (simp only [Prod.mk.injEq]; omega)

theorem reverse_m : κ.reverse.m = κ.m := MicroPath.len_reverse _

theorem reverse_X0 : κ.reverse.X0 = κ.X1 := by
  show (κ.core.reverse.pt 0).1 = (κ.core.pt κ.core.len).1
  rw [MicroPath.pt_reverse _ (Nat.zero_le _), Nat.sub_zero]

theorem reverse_y0 : κ.reverse.y0 = κ.y1 := by
  show (κ.core.reverse.pt 0).2 = (κ.core.pt κ.core.len).2
  rw [MicroPath.pt_reverse _ (Nat.zero_le _), Nat.sub_zero]

theorem reverse_X1 : κ.reverse.X1 = κ.X0 := by
  show (κ.core.reverse.pt κ.core.reverse.len).1 = (κ.core.pt 0).1
  rw [MicroPath.len_reverse, MicroPath.pt_reverse _ le_rfl, Nat.sub_self]

theorem reverse_y1 : κ.reverse.y1 = κ.y0 := by
  show (κ.core.reverse.pt κ.core.reverse.len).2 = (κ.core.pt 0).2
  rw [MicroPath.len_reverse, MicroPath.pt_reverse _ le_rfl, Nat.sub_self]

theorem cutPt_reverse (k : ℤ) : κ.reverse.cutPt k = κ.cutPt ((κ.m : ℤ) - k) := by
  have hm := κ.reverse_m
  by_cases hk : k ≤ 0
  · rw [κ.reverse.cutPt_ray0 hk, κ.cutPt_ray1 (by omega), reverse_X0, reverse_y0]
    refine Prod.ext rfl ?_
    show κ.y1 + κ.d1.coefficient * (-k) = κ.y1 + κ.d1.coefficient * (κ.m - k - κ.m)
    ring
  · by_cases hk2 : k ≤ κ.m
    · rw [κ.reverse.cutPt_core (by omega) (by omega), κ.cutPt_core (by omega) (by omega)]
      show κ.core.reverse.pt k.toNat = _
      rw [MicroPath.pt_reverse _ (by have := κ.m_eq; omega)]
      congr 1
      have := κ.m_eq
      omega
    · rw [κ.reverse.cutPt_ray1 (by omega), κ.cutPt_ray0 (by omega), reverse_X1, reverse_y1]
      refine Prod.ext rfl ?_
      show κ.y0 + κ.d0.coefficient * (k - κ.reverse.m) = κ.y0 + κ.d0.coefficient * (-(κ.m - k))
      rw [hm]
      ring

theorem reverse_isCutEdge (e : UnitEdge) : κ.reverse.isCutEdge e ↔ κ.isCutEdge e := by
  constructor
  · rintro ⟨k, h⟩
    refine ⟨κ.m - (k + 1), ?_⟩
    rw [κ.cutPt_reverse, κ.cutPt_reverse] at h
    rw [show (κ.m : ℤ) - (k + 1) + 1 = κ.m - k by ring]
    exact (UnitEdge.traverses_comm _ _ _).mp h
  · rintro ⟨k, h⟩
    refine ⟨κ.m - (k + 1), ?_⟩
    rw [κ.cutPt_reverse, κ.cutPt_reverse,
      show (κ.m : ℤ) - (κ.m - (k + 1)) = k + 1 by ring,
      show (κ.m : ℤ) - (κ.m - (k + 1) + 1) = k by ring]
    exact (UnitEdge.traverses_comm _ _ _).mp h

theorem sideParity_reverse (c : Cell) : κ.reverse.sideParity c = κ.sideParity c := by
  rw [sideParity_eq, sideParity_eq, reverse_m]
  have hcore : ∑ i ∈ Finset.range κ.m,
      ind (LeftCross c (κ.reverse.core.pt i) (κ.reverse.core.pt (i + 1))) =
      ∑ i ∈ Finset.range κ.m, ind (LeftCross c (κ.core.pt i) (κ.core.pt (i + 1))) := by
    rw [← Finset.sum_range_reflect (fun j => ind (LeftCross c (κ.core.pt j) (κ.core.pt (j + 1))))]
    apply Finset.sum_congr rfl
    intro i hi
    have hi := Finset.mem_range.mp hi
    have hm := κ.m_eq
    show ind (LeftCross c (κ.core.reverse.pt i) (κ.core.reverse.pt (i + 1))) = _
    rw [MicroPath.pt_reverse _ (by omega), MicroPath.pt_reverse _ (by omega)]
    apply ind_congr
    rw [leftCross_comm]
    have e1 : κ.core.len - (i + 1) = κ.m - 1 - i := by omega
    have e2 : κ.core.len - i = κ.m - 1 - i + 1 := by omega
    rw [e1, e2]
  rw [hcore]
  show _ + ind (RayRow κ.d1 κ.reverse.y0 c.2 ∧ κ.reverse.X0 ≤ c.1) +
    ind (RayRow κ.d0 κ.reverse.y1 c.2 ∧ κ.reverse.X1 ≤ c.1) = _
  rw [reverse_X0, reverse_y0, reverse_X1, reverse_y1]
  ring

theorem shift_traverses (e : UnitEdge) (τ p q : Point) :
    (e.shift τ).Traverses (p + τ) (q + τ) ↔ e.Traverses p q := by
  obtain ⟨a, b⟩ := p
  obtain ⟨c, d⟩ := q
  obtain ⟨u, v⟩ := τ
  rcases e with b | b <;> obtain ⟨b1, b2⟩ := b <;>
  simp only [UnitEdge.shift, UnitEdge.Traverses, UnitEdge.base, UnitEdge.tip,
    Prod.mk_add_mk, Prod.mk.injEq] <;> omega

theorem leftCell_add (p q τ : Point) : leftCell (p + τ) (q + τ) = leftCell p q + τ := by
  obtain ⟨a, b⟩ := p
  obtain ⟨c, d⟩ := q
  obtain ⟨u, v⟩ := τ
  unfold leftCell
  simp only [Prod.mk_add_mk]
  split_ifs <;> first | (exfalso; omega) |
    (simp only [Prod.mk_add_mk, Prod.mk.injEq, and_true, true_and]; try omega)

theorem rayRow_add (d : AxisSign) (y b X a u v : ℤ) :
    (RayRow d (y + v) (b + v) ∧ X + u ≤ a + u) ↔ (RayRow d y b ∧ X ≤ a) := by
  unfold RayRow
  have h1 : b + v + 1 ≤ y + v ↔ b + 1 ≤ y := by omega
  have h2 : y + v ≤ b + v ↔ y ≤ b := by omega
  have h3 : X + u ≤ a + u ↔ X ≤ a := by omega
  rw [h1, h2, h3]

theorem leftCross_add (c : Cell) (p q τ : Point) :
    LeftCross (c + τ) (p + τ) (q + τ) ↔ LeftCross c p q := by
  obtain ⟨a, b⟩ := p
  obtain ⟨c1, c2⟩ := c
  obtain ⟨d, e⟩ := q
  obtain ⟨u, v⟩ := τ
  simp only [LeftCross, Prod.mk_add_mk]
  omega

section Translate

variable (t : Position 2)

theorem translate_m : (κ.translate t).m = κ.m := MicroPath.len_translate _ _

theorem translate_X0 : (κ.translate t).X0 = κ.X0 + t 0 := by
  show ((κ.core.translate t).pt 0).1 = (κ.core.pt 0).1 + t 0
  rw [MicroPath.pt_translate _ _ (Nat.zero_le _)]; rfl

theorem translate_y0 : (κ.translate t).y0 = κ.y0 + t 1 := by
  show ((κ.core.translate t).pt 0).2 = (κ.core.pt 0).2 + t 1
  rw [MicroPath.pt_translate _ _ (Nat.zero_le _)]; rfl

theorem translate_X1 : (κ.translate t).X1 = κ.X1 + t 0 := by
  show ((κ.core.translate t).pt (κ.core.translate t).len).1 = (κ.core.pt κ.core.len).1 + t 0
  rw [MicroPath.len_translate, MicroPath.pt_translate _ _ le_rfl]; rfl

theorem translate_y1 : (κ.translate t).y1 = κ.y1 + t 1 := by
  show ((κ.core.translate t).pt (κ.core.translate t).len).2 = (κ.core.pt κ.core.len).2 + t 1
  rw [MicroPath.len_translate, MicroPath.pt_translate _ _ le_rfl]; rfl

theorem cutPt_translate (k : ℤ) :
    (κ.translate t).cutPt k = κ.cutPt k + MicroPath.tau t := by
  have hm := κ.translate_m t
  by_cases hk : k ≤ 0
  · rw [(κ.translate t).cutPt_ray0 hk, κ.cutPt_ray0 hk, translate_X0, translate_y0]
    refine Prod.ext rfl ?_
    show κ.y0 + t 1 + κ.d0.coefficient * (-k) = κ.y0 + κ.d0.coefficient * (-k) + t 1
    ring
  · by_cases hk2 : k ≤ κ.m
    · rw [(κ.translate t).cutPt_core (by omega) (by omega), κ.cutPt_core (by omega) (by omega)]
      show (κ.core.translate t).pt k.toNat = _
      rw [MicroPath.pt_translate _ _ (by have := κ.m_eq; omega)]
    · rw [(κ.translate t).cutPt_ray1 (by omega), κ.cutPt_ray1 (by omega), translate_X1, translate_y1,
        hm]
      refine Prod.ext rfl ?_
      show κ.y1 + t 1 + κ.d1.coefficient * (k - κ.m) = κ.y1 + κ.d1.coefficient * (k - κ.m) + t 1
      ring

theorem translate_onCut (p : Point) :
    (κ.translate t).OnCut (p + MicroPath.tau t) ↔ κ.OnCut p := by
  constructor
  · rintro ⟨k, hk⟩
    rw [κ.cutPt_translate] at hk
    exact ⟨k, add_right_cancel hk⟩
  · rintro ⟨k, hk⟩
    exact ⟨k, by rw [κ.cutPt_translate, hk]⟩

theorem translate_isCutStep (p q : Point) :
    (κ.translate t).IsCutStep (p + MicroPath.tau t) (q + MicroPath.tau t) ↔ κ.IsCutStep p q := by
  constructor
  · rintro ⟨k, hp, hq⟩
    rw [κ.cutPt_translate] at hp hq
    exact ⟨k, add_right_cancel hp, add_right_cancel hq⟩
  · rintro ⟨k, hp, hq⟩
    exact ⟨k, by rw [κ.cutPt_translate, hp], by rw [κ.cutPt_translate, hq]⟩

theorem translate_isCutEdge (e : UnitEdge) :
    (κ.translate t).isCutEdge (e.shift (MicroPath.tau t)) ↔ κ.isCutEdge e := by
  constructor
  · rintro ⟨k, hk⟩
    rw [κ.cutPt_translate, κ.cutPt_translate, shift_traverses] at hk
    exact ⟨k, hk⟩
  · rintro ⟨k, hk⟩
    exact ⟨k, by rw [κ.cutPt_translate, κ.cutPt_translate, shift_traverses]; exact hk⟩

theorem translate_sideParity (c : Cell) :
    (κ.translate t).sideParity (c + MicroPath.tau t) = κ.sideParity c := by
  rw [sideParity_eq, sideParity_eq, translate_m]
  have hcore : ∑ i ∈ Finset.range κ.m, ind (LeftCross (c + MicroPath.tau t)
      ((κ.translate t).core.pt i) ((κ.translate t).core.pt (i + 1))) =
      ∑ i ∈ Finset.range κ.m, ind (LeftCross c (κ.core.pt i) (κ.core.pt (i + 1))) := by
    apply Finset.sum_congr rfl
    intro i hi
    have hi := Finset.mem_range.mp hi
    have hm := κ.m_eq
    show ind (LeftCross _ ((κ.core.translate t).pt i) ((κ.core.translate t).pt (i + 1))) = _
    rw [MicroPath.pt_translate _ _ (by omega), MicroPath.pt_translate _ _ (by omega)]
    exact ind_congr (leftCross_add _ _ _ _)
  rw [hcore]
  have r0 : ind (RayRow (κ.translate t).d0 (κ.translate t).y0 (c + MicroPath.tau t).2 ∧
      (κ.translate t).X0 ≤ (c + MicroPath.tau t).1) = ind (RayRow κ.d0 κ.y0 c.2 ∧ κ.X0 ≤ c.1) := by
    apply ind_congr
    have hd0 : (κ.translate t).d0 = κ.d0 := rfl
    rw [hd0, translate_y0, translate_X0]
    simp only [MicroPath.tau, Prod.fst_add, Prod.snd_add]
    exact rayRow_add _ _ _ _ _ _ _
  have r1 : ind (RayRow (κ.translate t).d1 (κ.translate t).y1 (c + MicroPath.tau t).2 ∧
      (κ.translate t).X1 ≤ (c + MicroPath.tau t).1) = ind (RayRow κ.d1 κ.y1 c.2 ∧ κ.X1 ≤ c.1) := by
    apply ind_congr
    have hd1 : (κ.translate t).d1 = κ.d1 := rfl
    rw [hd1, translate_y1, translate_X1]
    simp only [MicroPath.tau, Prod.fst_add, Prod.snd_add]
    exact rayRow_add _ _ _ _ _ _ _
  rw [r0, r1]

theorem translate_leftValue : (κ.translate t).leftValue = κ.leftValue := by
  unfold leftValue
  have h := leftCell_add (κ.X0, κ.y0 + κ.d0.coefficient) (κ.X0, κ.y0) (MicroPath.tau t)
  rw [translate_X0, translate_y0]
  show (κ.translate t).sideParity (leftCell (κ.X0 + t 0, κ.y0 + t 1 + κ.d0.coefficient)
    (κ.X0 + t 0, κ.y0 + t 1)) = _
  have e1 : ((κ.X0 + t 0, κ.y0 + t 1 + κ.d0.coefficient) : Point) =
      (κ.X0, κ.y0 + κ.d0.coefficient) + MicroPath.tau t :=
    Prod.ext (by simp [MicroPath.tau]) (by simp [MicroPath.tau]; ring)
  have e2 : ((κ.X0 + t 0, κ.y0 + t 1) : Point) = (κ.X0, κ.y0) + MicroPath.tau t := by
    simp [MicroPath.tau]
  rw [e1, e2, h, translate_sideParity]

end Translate

/-- **G1.15 (translation).** Translation by `t` transports cut points, oriented cut steps, cut
edges, side parity, point parity, the calibration `leftValue` and all five point predicates. -/
theorem g1_15_translate (t : Position 2) :
    (∀ p, (κ.translate t).OnCut (p + MicroPath.tau t) ↔ κ.OnCut p) ∧
    (∀ p q, (κ.translate t).IsCutStep (p + MicroPath.tau t) (q + MicroPath.tau t) ↔
      κ.IsCutStep p q) ∧
    (∀ e : UnitEdge, (κ.translate t).isCutEdge (e.shift (MicroPath.tau t)) ↔ κ.isCutEdge e) ∧
    (∀ c, (κ.translate t).sideParity (c + MicroPath.tau t) = κ.sideParity c) ∧
    (∀ p, (κ.translate t).pointParity (p + MicroPath.tau t) = κ.pointParity p) ∧
    (κ.translate t).leftValue = κ.leftValue ∧
    (∀ p, (κ.translate t).StrictLeft (p + MicroPath.tau t) ↔ κ.StrictLeft p) ∧
    (∀ p, (κ.translate t).StrictRight (p + MicroPath.tau t) ↔ κ.StrictRight p) ∧
    (∀ p, (κ.translate t).ClosedLeft (p + MicroPath.tau t) ↔ κ.ClosedLeft p) ∧
    (∀ p, (κ.translate t).ClosedRight (p + MicroPath.tau t) ↔ κ.ClosedRight p) := by
  have hs := κ.translate_sideParity t
  have hv := κ.translate_leftValue t
  have ho := κ.translate_onCut t
  have hp : ∀ p, (κ.translate t).pointParity (p + MicroPath.tau t) = κ.pointParity p :=
    fun p => hs p
  refine ⟨ho, κ.translate_isCutStep t, κ.translate_isCutEdge t, hs, hp, hv, ?_, ?_, ?_, ?_⟩
  · intro p; unfold StrictLeft; rw [ho, hp, hv]
  · intro p; unfold StrictRight; rw [ho, hp, hv]
  · intro p; unfold ClosedLeft StrictLeft; rw [ho, hp, hv]
  · intro p; unfold ClosedRight StrictRight; rw [ho, hp, hv]

end TwoEndedCut

end Planar

end Geometry

end Tile



end

-- source: Tile.Geometry.Planar.TwoEndedCutSides
section

namespace Tile

namespace Geometry

namespace Planar

namespace TwoEndedCut

variable (κ : TwoEndedCut)

theorem DualAdj.symm {κ : TwoEndedCut} {c c' : Cell} (h : κ.DualAdj c c') : κ.DualAdj c' c := by
  unfold DualAdj at *
  tauto

theorem DualReach.symm {κ : TwoEndedCut} {c c' : Cell} (h : κ.DualReach c c') :
    κ.DualReach c' c := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hbc ih => exact Relation.ReflTransGen.head hbc.symm ih

theorem DualReach.trans {κ : TwoEndedCut} {c c' c'' : Cell} (h : κ.DualReach c c')
    (h' : κ.DualReach c' c'') : κ.DualReach c c'' := Relation.ReflTransGen.trans h h'

theorem DualAdj.parity {κ : TwoEndedCut} {c c' : Cell} (h : κ.DualAdj c c') :
    κ.sideParity c = κ.sideParity c' := by
  rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩
  · rw [κ.sideParity_east, ind_false _ h, add_zero]
  · rw [κ.sideParity_east, ind_false _ h, add_zero]
  · rw [κ.sideParity_north, ind_false _ h, add_zero]
  · rw [κ.sideParity_north, ind_false _ h, add_zero]

/-- **G1.6 (dual walks).** A finite dual-cell walk across non-cut edges has constant
side parity. -/
theorem DualReach.parity {κ : TwoEndedCut} {c c' : Cell} (h : κ.DualReach c c') :
    κ.sideParity c = κ.sideParity c' := by
  induction h with
  | refl => rfl
  | tail _ hbc ih => rw [ih, hbc.parity]

end TwoEndedCut

theorem sectorCell_east (a b : ℤ) : sectorCell (a, b) east = (a, b) := by
  rw [sectorCell, stepVector_east]; simpa using leftCell_east a b

theorem sectorCell_west (a b : ℤ) : sectorCell (a, b) west = (a - 1, b - 1) := by
  rw [sectorCell, stepVector_west]; simpa [sub_eq_add_neg] using leftCell_west a b

theorem sectorCell_north (a b : ℤ) : sectorCell (a, b) north = (a - 1, b) := by
  rw [sectorCell, stepVector_north]; simpa using leftCell_north a b

theorem sectorCell_south (a b : ℤ) : sectorCell (a, b) south = (a, b - 1) := by
  rw [sectorCell, stepVector_south]; simpa [sub_eq_add_neg] using leftCell_south a b

theorem traverses_other {e : UnitEdge} {p a b : Point} (h1 : e.Traverses p a)
    (h2 : e.Traverses p b) : a = b := by
  cases e <;>
    (simp only [UnitEdge.Traverses, UnitEdge.base, UnitEdge.tip, Prod.ext_iff] at h1 h2 ⊢; omega)

theorem exists_dir {p q : Point} (h : UnitStep p q) : ∃ d : Direction 2, q = p + stepVector d := by
  obtain ⟨a, b⟩ := p
  obtain ⟨c, d⟩ := q
  simp only [UnitStep] at h
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact ⟨east, by rw [stepVector_east]; simp only [Prod.mk_add_mk, Prod.mk.injEq]; omega⟩
  · exact ⟨west, by rw [stepVector_west]; simp only [Prod.mk_add_mk, Prod.mk.injEq]; omega⟩
  · exact ⟨north, by rw [stepVector_north]; simp only [Prod.mk_add_mk, Prod.mk.injEq]; omega⟩
  · exact ⟨south, by rw [stepVector_south]; simp only [Prod.mk_add_mk, Prod.mk.injEq]; omega⟩

theorem rightCell_sector (p : Point) (d : Direction 2) :
    rightCell p (p + stepVector d) = sectorCell p (turnRight d) := by
  obtain ⟨a, b⟩ := p
  rcases direction_cases d with rfl | rfl | rfl | rfl
  · rw [turnRight_east, sectorCell_south, stepVector_east]; simpa using rightCell_east a b
  · rw [turnRight_west, sectorCell_north, stepVector_west]
    simpa [sub_eq_add_neg] using rightCell_west a b
  · rw [turnRight_north, sectorCell_east, stepVector_north]; simpa using rightCell_north a b
  · rw [turnRight_south, sectorCell_west, stepVector_south]
    simpa [sub_eq_add_neg] using rightCell_south a b

theorem turnRight_turnLeft (h : Direction 2) : turnRight (turnLeft h) = h := by
  rcases direction_cases h with rfl | rfl | rfl | rfl <;> decide

theorem turnRight_opposite (h : Direction 2) : turnRight h.opposite = turnLeft h := by
  rcases direction_cases h with rfl | rfl | rfl | rfl <;> decide

theorem turnRight_turnRight (h : Direction 2) : turnRight (turnRight h) = h.opposite := by
  rcases direction_cases h with rfl | rfl | rfl | rfl <;> decide

theorem stepVector_injective : Function.Injective stepVector := fun _ _ hab =>
  Direction.step_injective (Point.ofPosition_injective hab)

theorem stepVector_opposite (d : Direction 2) : stepVector d.opposite = -stepVector d := by
  apply Prod.ext <;> simp [stepVector, Point.ofPosition, Direction.step_opposite]

theorem dr_left {A : Cell → Cell → Prop} (S : Direction 2 → Cell) (h o : Direction 2)
    (ho : o ≠ h.opposite)
    (hadj : ∀ d, ¬(d = h.opposite ∨ d = o) → A (S d) (S (turnRight d))) :
    Relation.ReflTransGen A (S (turnLeft h)) (S o) := by
  rcases (nonbacktracking_iff h o).mp ho with h1 | h1 | h1
  · rw [h1]
  · rw [h1] at hadj ⊢
    have := hadj (turnLeft h) (by
      rintro (e | e)
      · exact turnLeft_ne_opposite h e
      · exact turnLeft_ne_self h e)
    rw [turnRight_turnLeft] at this
    exact Relation.ReflTransGen.single this
  · rw [h1] at hadj ⊢
    have h1' := hadj (turnLeft h) (by
      rintro (e | e)
      · exact turnLeft_ne_opposite h e
      · exact turnLeft_ne_turnRight h e)
    rw [turnRight_turnLeft] at h1'
    have h2' := hadj h (by
      rintro (e | e)
      · exact Direction.opposite_ne_self h e.symm
      · exact turnRight_ne_self h e.symm)
    exact Relation.ReflTransGen.head h1' (Relation.ReflTransGen.single h2')

theorem dr_right {A : Cell → Cell → Prop} (S : Direction 2 → Cell) (hsymm : ∀ a b, A a b → A b a)
    (h o : Direction 2) (ho : o ≠ h.opposite)
    (hadj : ∀ d, ¬(d = h.opposite ∨ d = o) → A (S d) (S (turnRight d))) :
    Relation.ReflTransGen A (S h.opposite) (S (turnRight o)) := by
  rcases (nonbacktracking_iff h o).mp ho with h1 | h1 | h1
  · rw [h1] at hadj ⊢
    rw [turnRight_turnLeft]
    have a1 := hadj (turnRight h) (by
      rintro (e | e)
      · exact turnRight_ne_opposite h e
      · exact turnLeft_ne_turnRight h e.symm)
    rw [turnRight_turnRight] at a1
    have a2 := hadj h (by
      rintro (e | e)
      · exact Direction.opposite_ne_self h e.symm
      · exact turnLeft_ne_self h e.symm)
    exact Relation.ReflTransGen.head (hsymm _ _ a1)
      (Relation.ReflTransGen.single (hsymm _ _ a2))
  · rw [h1] at hadj ⊢
    have a1 := hadj (turnRight h) (by
      rintro (e | e)
      · exact turnRight_ne_opposite h e
      · exact turnRight_ne_self h e)
    rw [turnRight_turnRight] at a1
    exact Relation.ReflTransGen.single (hsymm _ _ a1)
  · rw [h1, turnRight_turnRight]

namespace TwoEndedCut

variable (κ : TwoEndedCut)

/-- Cut-ness of an edge at the cut point `cutPt k`: exactly when the other endpoint is the
predecessor or the successor. -/
theorem isCutEdge_at_iff {e : UnitEdge} {p q : Point} {k : ℤ} (hk : κ.cutPt k = p)
    (he : e.Traverses p q) :
    κ.isCutEdge e ↔ (q = κ.cutPt (k - 1) ∨ q = κ.cutPt (k + 1)) := by
  subst hk
  constructor
  · intro hc
    have hb : e.base = κ.cutPt k ∨ e.tip = κ.cutPt k := by
      rcases he with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl h1.symm
      · exact Or.inr h1.symm
    rcases κ.cutEdge_at hb hc with h | h
    · left
      exact (traverses_other ((UnitEdge.traverses_comm _ _ _).mp h) he).symm
    · right
      exact (traverses_other h he).symm
  · rintro (rfl | rfl)
    · refine ⟨k - 1, ?_⟩
      rw [sub_add_cancel]
      exact (UnitEdge.traverses_comm _ _ _).mp he
    · exact ⟨k, he⟩

theorem star_of_steps {u p v : Point} (h1 : κ.IsCutStep u p) (h2 : κ.IsCutStep p v) :
    ∃ k : ℤ, κ.cutPt (k - 1) = u ∧ κ.cutPt k = p ∧ κ.cutPt (k + 1) = v := by
  obtain ⟨i, hi1, hi2⟩ := h1
  obtain ⟨j, hj1, hj2⟩ := h2
  have : j = i + 1 := κ.cutPt_injective (hj1.trans hi2.symm)
  subst this
  exact ⟨i + 1, by rw [add_sub_cancel_right]; exact hi1, hj1, hj2⟩

/-- The edge leaving `p` in direction `d` has the sector of `d` and the next sector clockwise as
its two flanks. -/
theorem sector_edge (p : Point) (d : Direction 2) :
    ∃ e : UnitEdge, e.Traverses p (p + stepVector d) ∧
      ((sectorCell p d = e.flankHi ∧ sectorCell p (turnRight d) = e.flankLo) ∨
        (sectorCell p d = e.flankLo ∧ sectorCell p (turnRight d) = e.flankHi)) := by
  obtain ⟨a, b⟩ := p
  rcases direction_cases d with rfl | rfl | rfl | rfl
  · refine ⟨.horizontal (a, b), ?_, ?_⟩
    · rw [stepVector_east]
      left
      simp [UnitEdge.base, UnitEdge.tip]
    · rw [turnRight_east, sectorCell_east, sectorCell_south]
      left; simp [UnitEdge.flankHi, UnitEdge.flankLo]
  · refine ⟨.horizontal (a - 1, b), ?_, ?_⟩
    · rw [stepVector_west]
      right
      simp [UnitEdge.base, UnitEdge.tip, sub_eq_add_neg]
    · rw [turnRight_west, sectorCell_west, sectorCell_north]
      right; simp [UnitEdge.flankHi, UnitEdge.flankLo]
  · refine ⟨.vertical (a, b), ?_, ?_⟩
    · rw [stepVector_north]
      left
      simp [UnitEdge.base, UnitEdge.tip]
    · rw [turnRight_north, sectorCell_north, sectorCell_east]
      right; simp [UnitEdge.flankHi, UnitEdge.flankLo]
  · refine ⟨.vertical (a, b - 1), ?_, ?_⟩
    · rw [stepVector_south]
      right
      simp [UnitEdge.base, UnitEdge.tip, sub_eq_add_neg]
    · rw [turnRight_south, sectorCell_south, sectorCell_west]
      left; simp [UnitEdge.flankHi, UnitEdge.flankLo]

/-- The flanks of a non-cut edge are dual-adjacent. -/
theorem dualAdj_of_flanks (e : UnitEdge) (hnc : ¬κ.isCutEdge e) :
    κ.DualAdj e.flankLo e.flankHi := by
  cases e with
  | horizontal b =>
    obtain ⟨a, c⟩ := b
    refine Or.inr (Or.inr (Or.inl ⟨?_, ?_⟩))
    · simp [UnitEdge.flankLo, UnitEdge.flankHi, Cell.north]
    · simpa [UnitEdge.flankLo, Cell.northEdge] using hnc
  | vertical b =>
    obtain ⟨a, c⟩ := b
    refine Or.inl ⟨?_, ?_⟩
    · simp [UnitEdge.flankLo, UnitEdge.flankHi, Cell.east]
    · simpa [UnitEdge.flankLo, Cell.eastEdge] using hnc

theorem sideParity_LF (i : ℤ) : κ.sideParity (κ.LF i) = κ.leftValue := (κ.step_cells i).1

theorem sideParity_RF (i : ℤ) : κ.sideParity (κ.RF i) = κ.leftValue + 1 := (κ.step_cells i).2

/-- Local data at the cut point `cutPt j`: the headings `h` (in) and `o` (out), the flank cells
as sectors, and dual adjacency of consecutive sectors across the non-cut edges. -/
theorem star_data (j : ℤ) :
    ∃ h o : Direction 2, o ≠ h.opposite ∧
      leftCell (κ.cutPt (j - 1)) (κ.cutPt j) = sectorCell (κ.cutPt j) (turnLeft h) ∧
      leftCell (κ.cutPt j) (κ.cutPt (j + 1)) = sectorCell (κ.cutPt j) o ∧
      rightCell (κ.cutPt (j - 1)) (κ.cutPt j) = sectorCell (κ.cutPt j) h.opposite ∧
      rightCell (κ.cutPt j) (κ.cutPt (j + 1)) = sectorCell (κ.cutPt j) (turnRight o) ∧
      ∀ d, ¬(d = h.opposite ∨ d = o) →
        κ.DualAdj (sectorCell (κ.cutPt j) d) (sectorCell (κ.cutPt j) (turnRight d)) := by
  have hu : UnitStep (κ.cutPt (j - 1)) (κ.cutPt j) := by
    simpa using κ.cutPt_unitStep (j - 1)
  obtain ⟨h, hh⟩ := exists_dir hu
  obtain ⟨o, ho⟩ := exists_dir (κ.cutPt_unitStep j)
  obtain ⟨p, hp⟩ : ∃ p, κ.cutPt j = p := ⟨_, rfl⟩
  rw [hp] at hh ho hu ⊢
  have hpu : κ.cutPt (j - 1) = p + stepVector h.opposite := by
    rw [stepVector_opposite, hh]; exact (add_neg_cancel_right _ _).symm
  have hoh : o ≠ h.opposite := by
    intro hoo
    have : κ.cutPt (j + 1) = κ.cutPt (j - 1) := by rw [ho, hpu, hoo]
    have := κ.cutPt_injective this
    omega
  refine ⟨h, o, hoh, ?_, ?_, ?_, ?_, ?_⟩
  · rw [leftCell_swap hu.symm, hpu, rightCell_sector, turnRight_opposite]
  · rw [ho]; rfl
  · rw [← leftCell_swap hu, hpu]; rfl
  · rw [ho, rightCell_sector]
  · intro d hd
    obtain ⟨e, he, hfl⟩ := sector_edge p d
    have hnc : ¬κ.isCutEdge e := by
      rw [κ.isCutEdge_at_iff hp he]
      rintro (hc | hc)
      · apply hd; left
        rw [hpu] at hc
        exact stepVector_injective (add_left_cancel hc)
      · apply hd; right
        rw [ho] at hc
        exact stepVector_injective (add_left_cancel hc)
    rcases hfl with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2]; exact (κ.dualAdj_of_flanks e hnc).symm
    · rw [h1, h2]; exact κ.dualAdj_of_flanks e hnc

theorem LF_step (i : ℤ) : κ.DualReach (κ.LF i) (κ.LF (i + 1)) := by
  obtain ⟨h, o, ho, e1, e2, -, -, hadj⟩ := κ.star_data (i + 1)
  have := dr_left (A := κ.DualAdj) (sectorCell (κ.cutPt (i + 1))) h o ho hadj
  rw [← e1, ← e2, add_sub_cancel_right] at this
  exact this

theorem RF_step (i : ℤ) : κ.DualReach (κ.RF i) (κ.RF (i + 1)) := by
  obtain ⟨h, o, ho, -, -, e3, e4, hadj⟩ := κ.star_data (i + 1)
  have := dr_right (A := κ.DualAdj) (sectorCell (κ.cutPt (i + 1))) (fun _ _ h => h.symm) h o ho hadj
  rw [← e3, ← e4, add_sub_cancel_right] at this
  exact this

theorem DualReach.single {c c' : Cell} (h : κ.DualAdj c c') : κ.DualReach c c' :=
  Relation.ReflTransGen.single h

theorem LF_reach_nat (i : ℤ) (n : ℕ) : κ.DualReach (κ.LF i) (κ.LF (i + n)) := by
  induction n with
  | zero => simp only [Nat.cast_zero, add_zero]; exact Relation.ReflTransGen.refl
  | succ n ih =>
    have := κ.LF_step (i + n)
    rw [show i + ((n + 1 : ℕ) : ℤ) = i + n + 1 by push_cast; ring]
    exact ih.trans this

theorem LF_conn (j k : ℤ) : κ.DualReach (κ.LF j) (κ.LF k) := by
  rcases le_total j k with h | h
  · have := κ.LF_reach_nat j (k - j).toNat
    rwa [show j + ((k - j).toNat : ℤ) = k by omega] at this
  · have := κ.LF_reach_nat k (j - k).toNat
    rw [show k + ((j - k).toNat : ℤ) = j by omega] at this
    exact this.symm

theorem RF_reach_nat (i : ℤ) (n : ℕ) : κ.DualReach (κ.RF i) (κ.RF (i + n)) := by
  induction n with
  | zero => simp only [Nat.cast_zero, add_zero]; exact Relation.ReflTransGen.refl
  | succ n ih =>
    have := κ.RF_step (i + n)
    rw [show i + ((n + 1 : ℕ) : ℤ) = i + n + 1 by push_cast; ring]
    exact ih.trans this

theorem RF_conn (j k : ℤ) : κ.DualReach (κ.RF j) (κ.RF k) := by
  rcases le_total j k with h | h
  · have := κ.RF_reach_nat j (k - j).toNat
    rwa [show j + ((k - j).toNat : ℤ) = k by omega] at this
  · have := κ.RF_reach_nat k (j - k).toNat
    rw [show k + ((j - k).toNat : ℤ) = j by omega] at this
    exact this.symm

end TwoEndedCut

theorem flank_pair {e : UnitEdge} {p q : Point} (h : e.Traverses p q) :
    (leftCell p q = e.flankHi ∧ leftCell q p = e.flankLo) ∨
      (leftCell p q = e.flankLo ∧ leftCell q p = e.flankHi) := by
  cases e with
  | horizontal b =>
    obtain ⟨a, c⟩ := b
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · left
      simp only [UnitEdge.base, UnitEdge.tip, UnitEdge.flankHi, UnitEdge.flankLo]
      exact ⟨leftCell_east a c, leftCell_from_east a c⟩
    · right
      simp only [UnitEdge.base, UnitEdge.tip, UnitEdge.flankHi, UnitEdge.flankLo]
      exact ⟨leftCell_from_east a c, leftCell_east a c⟩
  | vertical b =>
    obtain ⟨a, c⟩ := b
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · right
      simp only [UnitEdge.base, UnitEdge.tip, UnitEdge.flankHi, UnitEdge.flankLo]
      exact ⟨leftCell_north a c, leftCell_from_north a c⟩
    · left
      simp only [UnitEdge.base, UnitEdge.tip, UnitEdge.flankHi, UnitEdge.flankLo]
      exact ⟨leftCell_from_north a c, leftCell_north a c⟩

namespace TwoEndedCut

variable (κ : TwoEndedCut)

theorem cutEdge_flanks {e : UnitEdge} (hc : κ.isCutEdge e) :
    ∃ k, (e.flankHi = κ.LF k ∧ e.flankLo = κ.RF k) ∨
      (e.flankLo = κ.LF k ∧ e.flankHi = κ.RF k) := by
  obtain ⟨k, hk⟩ := hc
  refine ⟨k, ?_⟩
  have hr : leftCell (κ.cutPt (k + 1)) (κ.cutPt k) = κ.RF k := leftCell_swap (κ.cutPt_unitStep k)
  rcases flank_pair hk with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl ⟨h1.symm, h2.symm.trans hr⟩
  · exact Or.inr ⟨h1.symm, h2.symm.trans hr⟩

theorem good_of_reach {c c' : Cell} (h : κ.DualReach c c') (hg : κ.Good c') : κ.Good c := by
  rcases hg with hg | hg
  · exact Or.inl (h.trans hg)
  · exact Or.inr (h.trans hg)

theorem good_LF (k : ℤ) : κ.Good (κ.LF k) := Or.inl (κ.LF_conn k 0)

theorem good_RF (k : ℤ) : κ.Good (κ.RF k) := Or.inr (κ.RF_conn k 0)

theorem good_flanks {e : UnitEdge} (hc : κ.isCutEdge e) :
    κ.Good e.flankHi ∧ κ.Good e.flankLo := by
  obtain ⟨k, h | h⟩ := κ.cutEdge_flanks hc
  · rw [h.1, h.2]; exact ⟨κ.good_LF k, κ.good_RF k⟩
  · rw [h.1, h.2]; exact ⟨κ.good_RF k, κ.good_LF k⟩

/-- Reaching a flank: if a column `X` of vertical cut edges runs down to a row `Y` and no other
vertical edge at or below row `Y` is a cut edge, every cell is dual-connected to a flank. -/
theorem good_all (X Y : ℤ) (hcol : ∀ y ≤ Y, κ.isCutEdge (.vertical (X, y)))
    (hoth : ∀ x y, y ≤ Y → x ≠ X → ¬κ.isCutEdge (.vertical (x, y))) : ∀ c : Cell, κ.Good c := by
  have hadjE : ∀ x y, y ≤ Y → x + 1 ≠ X → κ.DualAdj (x, y) (x + 1, y) := by
    intro x y hy hx
    exact Or.inl ⟨rfl, hoth _ _ hy hx⟩
  have row : ∀ y ≤ Y, ∀ x, κ.Good (x, y) := by
    intro y hy x
    have hE : κ.Good (X, y) := (κ.good_flanks (hcol y hy)).1
    have hW : κ.Good (X - 1, y) := (κ.good_flanks (hcol y hy)).2
    have east : ∀ n : ℕ, κ.Good (X + n, y) := by
      intro n
      induction n with
      | zero => simpa using hE
      | succ n ih =>
        have hA : κ.DualAdj (X + n, y) (X + n + 1, y) := hadjE (X + n) y hy (by omega)
        have : κ.DualReach (X + ((n + 1 : ℕ) : ℤ), y) (X + n, y) := by
          rw [show X + ((n + 1 : ℕ) : ℤ) = X + n + 1 by push_cast; ring]
          exact (DualReach.single (κ := κ) hA).symm
        exact κ.good_of_reach this ih
    have west : ∀ n : ℕ, κ.Good (X - 1 - n, y) := by
      intro n
      induction n with
      | zero => simpa using hW
      | succ n ih =>
        have hA : κ.DualAdj (X - 1 - n - 1, y) (X - 1 - n - 1 + 1, y) :=
          hadjE (X - 1 - n - 1) y hy (by omega)
        rw [show X - 1 - (n : ℤ) - 1 + 1 = X - 1 - n by ring] at hA
        have : κ.DualReach (X - 1 - ((n + 1 : ℕ) : ℤ), y) (X - 1 - n, y) := by
          rw [show X - 1 - ((n + 1 : ℕ) : ℤ) = X - 1 - n - 1 by push_cast; ring]
          exact DualReach.single (κ := κ) hA
        exact κ.good_of_reach this ih
    by_cases hx : X ≤ x
    · have := east (x - X).toNat
      rwa [show X + ((x - X).toNat : ℤ) = x by omega] at this
    · have := west (X - 1 - x).toNat
      rwa [show X - 1 - ((X - 1 - x).toNat : ℤ) = x by omega] at this
  have up : ∀ n : ℕ, ∀ x, κ.Good (x, Y + n) := by
    intro n
    induction n with
    | zero => intro x; simpa using row Y le_rfl x
    | succ n ih =>
      intro x
      rw [show Y + ((n + 1 : ℕ) : ℤ) = Y + n + 1 by push_cast; ring]
      by_cases hc : κ.isCutEdge (.horizontal (x, Y + n + 1))
      · exact (κ.good_flanks hc).1
      · have hA : κ.DualAdj (x, Y + n) (x, Y + n + 1) := Or.inr (Or.inr (Or.inl ⟨rfl, hc⟩))
        exact κ.good_of_reach (DualReach.single (κ := κ) hA).symm (ih x)
  rintro ⟨x, y⟩
  by_cases hy : y ≤ Y
  · exact row y hy x
  · have := up (y - Y).toNat x
    rwa [show Y + ((y - Y).toNat : ℤ) = y by omega] at this

/-- For a (south, north) cut every cell is dual-connected to a flank. -/
theorem good_all_negpos (hd0 : κ.d0 = .negative) (hd1 : κ.d1 = .positive) :
    ∀ c : Cell, κ.Good c := by
  obtain ⟨B, hB, -⟩ := κ.exists_covers []
  have hc0 : κ.d0.coefficient = -1 := (negative_iff _).mp hd0
  have hc1 : κ.d1.coefficient = 1 := (positive_iff _).mp hd1
  have low : ∀ j : ℤ, (κ.cutPt j).2 < B.ymin → j ≤ 0 ∧ κ.cutPt j = (κ.X0, κ.y0 + j) := by
    intro j hj
    rcases κ.cls j with ⟨hj0, e⟩ | ⟨n, rfl, hn, e⟩ | ⟨hjm, e⟩
    · refine ⟨hj0, ?_⟩
      rw [e, hc0]
      exact Prod.ext rfl (by simp only []; ring)
    · exfalso
      have h1 := hB n hn
      simp only [Box.Contains] at h1
      have e2 : (κ.cutPt (n : ℤ)).2 = (κ.core.pt n).2 := congrArg Prod.snd e
      omega
    · exfalso
      have h1 := hB κ.m le_rfl
      simp only [Box.Contains] at h1
      have e2 : (κ.cutPt j).2 = κ.y1 + κ.d1.coefficient * (j - κ.m) := congrArg Prod.snd e
      have h' : κ.y1 = (κ.core.pt κ.m).2 := rfl
      rw [hc1] at e2
      omega
  have hy0 : B.ymin ≤ κ.y0 := (hB 0 (Nat.zero_le _)).2.2.1
  apply κ.good_all κ.X0 (B.ymin - 2)
  · intro y hy
    refine ⟨y - κ.y0, Or.inl ⟨?_, ?_⟩⟩
    · rw [κ.cutPt_ray0 (by omega), hc0]
      exact Prod.ext rfl (by show _ = y; ring)
    · rw [κ.cutPt_ray0 (by omega), hc0]
      exact Prod.ext rfl (by show _ = y + 1; ring)
  · intro x y hy hx hc
    obtain ⟨k, hk⟩ := hc
    rcases hk with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have hl := low k (by rw [h1]; show y < B.ymin; omega)
      exact hx (congrArg Prod.fst (h1.symm.trans hl.2))
    · have hl := low (k + 1) (by rw [h2]; show y < B.ymin; omega)
      exact hx (congrArg Prod.fst (h2.symm.trans hl.2))

theorem dualAdj_reverse {c c' : Cell} (h : κ.reverse.DualAdj c c') : κ.DualAdj c c' := by
  unfold DualAdj at *
  simpa only [reverse_isCutEdge] using h

theorem dualReach_reverse {c c' : Cell} (h : κ.reverse.DualReach c c') : κ.DualReach c c' := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hbc ih => exact Relation.ReflTransGen.tail ih (κ.dualAdj_reverse hbc)

theorem g1_10_negpos (hd0 : κ.d0 = .negative) (hd1 : κ.d1 = .positive) (c c' : Cell)
    (h : κ.sideParity c = κ.sideParity c') : κ.DualReach c c' := by
  have g := κ.good_all_negpos hd0 hd1
  have p1 := κ.sideParity_LF 0
  have p2 := κ.sideParity_RF 0
  have hz : ∀ a : ZMod 2, a ≠ a + 1 := by decide
  rcases g c with a | a <;> rcases g c' with b | b
  · exact a.trans b.symm
  · exfalso
    have e1 := a.parity
    have e2 := b.parity
    rw [p1] at e1
    rw [p2] at e2
    exact hz _ (e1.symm.trans (h.trans e2))
  · exfalso
    have e1 := a.parity
    have e2 := b.parity
    rw [p2] at e1
    rw [p1] at e2
    exact hz _ (e2.symm.trans (h.symm.trans e1))
  · exact a.trans b.symm

/-- **G1.10 (two dual components, mixed tails).**  For a cut with one south and one north tail,
two cells have equal side parity iff they are joined by a finite dual walk across non-cut edges;
both labels occur, so these are exactly the two non-empty dual components. -/
theorem g1_10 (hmix : κ.d0 ≠ κ.d1) :
    (∀ c c' : Cell, κ.sideParity c = κ.sideParity c' ↔ κ.DualReach c c') ∧
      (∃ c, κ.LeftCell c) ∧ (∃ c, κ.RightCell c) := by
  refine ⟨fun c c' => ⟨?_, fun h => h.parity⟩, ?_, ?_⟩
  · intro h
    cases hd0 : κ.d0 <;> cases hd1 : κ.d1
    · exact absurd (hd0.trans hd1.symm) hmix
    · exact κ.g1_10_negpos hd0 hd1 c c' h
    · have := κ.reverse.g1_10_negpos (by simpa [reverse] using hd1)
        (by simpa [reverse] using hd0) c c' (by rw [κ.sideParity_reverse, κ.sideParity_reverse]; exact h)
      exact κ.dualReach_reverse this
    · exact absurd (hd0.trans hd1.symm) hmix
  · obtain ⟨c, -, hc⟩ := (κ.g1_8.2 (κ.cutPt 0) ⟨0, rfl⟩).1
    exact ⟨c, hc⟩
  · obtain ⟨c, -, hc⟩ := (κ.g1_8.2 (κ.cutPt 0) ⟨0, rfl⟩).2
    exact ⟨c, hc⟩

/-- Both flank cells of an edge are incident to both of its endpoints. -/
theorem flank_incident {e : UnitEdge} {p q : Point} (h : e.Traverses p q) :
    (CellIncident p e.flankLo ∧ CellIncident p e.flankHi) ∧
      (CellIncident q e.flankLo ∧ CellIncident q e.flankHi) := by
  cases e with
  | horizontal b =>
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      (simp [CellIncident, UnitEdge.flankLo, UnitEdge.flankHi, UnitEdge.base, UnitEdge.tip]) <;>
      omega
  | vertical b =>
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      (simp [CellIncident, UnitEdge.flankLo, UnitEdge.flankHi, UnitEdge.base, UnitEdge.tip]) <;>
      omega

/-- A cut edge only joins cut points. -/
theorem onCut_of_cutEdge {e : UnitEdge} {p q : Point} (h : e.Traverses p q)
    (hc : κ.isCutEdge e) : κ.OnCut p ∧ κ.OnCut q := by
  have := κ.cutEdge_endpoints hc
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact this
  · exact ⟨this.2, this.1⟩

/-- Off-cut endpoint: the flank cells of a non-cut-edge step carry that endpoint's parity. -/
theorem flank_parity_of_offcut {e : UnitEdge} {p q : Point} (h : e.Traverses p q)
    (hq : ¬κ.OnCut q) :
    κ.sideParity e.flankLo = κ.pointParity q ∧ κ.sideParity e.flankHi = κ.pointParity q ∧
      ¬κ.isCutEdge e := by
  have hi := (flank_incident h).2
  exact ⟨κ.cells_at_offcut hq hi.1, κ.cells_at_offcut hq hi.2,
    fun hc => hq (κ.onCut_of_cutEdge h hc).2⟩

theorem dualAdj_edge {a b : Cell} (h : κ.DualAdj a b) :
    ∃ e : UnitEdge, ¬κ.isCutEdge e ∧
      ((a = e.flankLo ∧ b = e.flankHi) ∨ (a = e.flankHi ∧ b = e.flankLo)) := by
  obtain ⟨x, y⟩ := a
  obtain ⟨x', y'⟩ := b
  rcases h with ⟨hb, hn⟩ | ⟨ha, hn⟩ | ⟨hb, hn⟩ | ⟨ha, hn⟩
  · refine ⟨Cell.eastEdge (x, y), hn, Or.inl ⟨?_, ?_⟩⟩
    · simp [Cell.eastEdge, UnitEdge.flankLo]
    · simpa [Cell.eastEdge, UnitEdge.flankHi, Cell.east] using hb
  · refine ⟨Cell.eastEdge (x', y'), hn, Or.inr ⟨?_, ?_⟩⟩
    · simpa [Cell.eastEdge, UnitEdge.flankHi, Cell.east] using ha
    · simp [Cell.eastEdge, UnitEdge.flankLo]
  · refine ⟨Cell.northEdge (x, y), hn, Or.inl ⟨?_, ?_⟩⟩
    · simp [Cell.northEdge, UnitEdge.flankLo]
    · simpa [Cell.northEdge, UnitEdge.flankHi, Cell.north] using hb
  · refine ⟨Cell.northEdge (x', y'), hn, Or.inr ⟨?_, ?_⟩⟩
    · simpa [Cell.northEdge, UnitEdge.flankHi, Cell.north] using ha
    · simp [Cell.northEdge, UnitEdge.flankLo]

theorem zmod2_eq_of_ne_add_one (a b : ZMod 2) (h : a ≠ b + 1) : a = b := by revert a b; decide

theorem nest_step (σ : TwoEndedCut) (hc : κ.CurveInClosedRight σ) {a b : Cell}
    (hab : κ.DualAdj a b) (ha : κ.LeftCell a) : σ.sideParity a = σ.sideParity b := by
  obtain ⟨e, hne, hfl⟩ := κ.dualAdj_edge hab
  have hpar := κ.flank_parity_eq_of_not e hne
  have hs : ¬σ.isCutEdge e := by
    intro hs
    rcases hc e hs with hk | ⟨hr1, hr2⟩
    · exact hne hk
    · rcases hfl with ⟨h1, -⟩ | ⟨h1, -⟩
      · rw [h1] at ha
        exact zmod2_not_self_add_one _ (ha.symm.trans hr1)
      · rw [h1] at ha
        exact zmod2_not_self_add_one _ (ha.symm.trans hr2)
  have := σ.flank_parity_eq_of_not e hs
  rcases hfl with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1, h2]; exact this.symm
  · rw [h1, h2]; exact this

theorem nest_cell (σ : TwoEndedCut) (hmix : κ.d0 ≠ κ.d1) (hc : κ.CurveInClosedRight σ)
    (w : Cell) (hwk : κ.LeftCell w) (hws : σ.LeftCell w) (c : Cell) (hck : κ.LeftCell c) :
    σ.LeftCell c := by
  have hreach : κ.DualReach c w := ((κ.g1_10 hmix).1 c w).mp (hck.trans hwk.symm)
  have key : ∀ b, κ.DualReach c b → σ.sideParity c = σ.sideParity b := by
    intro b hb
    induction hb with
    | refl => rfl
    | @tail b' b hcb' hbb ih =>
      have hp : κ.LeftCell b' := by
        unfold LeftCell; rw [← DualReach.parity (κ := κ) hcb']; exact hck
      rw [ih]; exact κ.nest_step σ hc hbb hp
  unfold LeftCell
  rw [key w hreach]
  exact hws

theorem sigma_closedRight (σ : TwoEndedCut) (hc : κ.CurveInClosedRight σ) {p : Point}
    (hp : σ.OnCut p) : κ.ClosedRight p := by
  obtain ⟨j, rfl⟩ := hp
  obtain ⟨e, he⟩ := UnitEdge.exists_traverses (σ.cutPt_unitStep j)
  rcases hc e ⟨j, he⟩ with hk | ⟨hr1, hr2⟩
  · exact Or.inl (κ.onCut_of_cutEdge he hk).1
  · by_cases hon : κ.OnCut (σ.cutPt j)
    · exact Or.inl hon
    · right
      refine ⟨hon, ?_⟩
      have hi := (flank_incident he).1
      rw [← κ.cells_at_offcut hon hi.1]
      exact hr1

theorem strictLeft_not_sigma (σ : TwoEndedCut) (hc : κ.CurveInClosedRight σ) {p : Point}
    (hp : κ.StrictLeft p) : ¬σ.OnCut p := by
  intro hs
  rcases κ.sigma_closedRight σ hc hs with h | h
  · exact hp.1 h
  · exact zmod2_not_self_add_one _ (hp.2.symm.trans h.2)

/-- **G1.11 (nesting, mixed tails).** If `σ` lies in the closed right side of `κ` and `w` is a
cell that is left for both cuts, then `κ`-left cells are `σ`-left, and consequently
`StrictLeft κ ⊆ StrictLeft σ`, `ClosedRight σ ⊆ ClosedRight κ`, `StrictRight σ ⊆
StrictRight κ`, and a `κ`-cut point that is not on the `σ`-cut is strictly left of `σ`. -/
theorem g1_11 (σ : TwoEndedCut) (hmix : κ.d0 ≠ κ.d1) (_hmixσ : σ.d0 ≠ σ.d1)
    (hc : κ.CurveInClosedRight σ) (w : Cell) (hwk : κ.LeftCell w) (hws : σ.LeftCell w) :
    (∀ c, κ.LeftCell c → σ.LeftCell c) ∧
    (∀ p, κ.StrictLeft p → σ.StrictLeft p) ∧
    (∀ p, σ.ClosedRight p → κ.ClosedRight p) ∧
    (∀ p, σ.StrictRight p → κ.StrictRight p) ∧
    (∀ p, κ.OnCut p → ¬σ.OnCut p → σ.StrictLeft p) := by
  have hcell := κ.nest_cell σ hmix hc w hwk hws
  have hsl : ∀ p, κ.StrictLeft p → σ.StrictLeft p := fun p hp =>
    ⟨κ.strictLeft_not_sigma σ hc hp, hcell p hp.2⟩
  have hon : ∀ p, κ.OnCut p → ¬σ.OnCut p → σ.StrictLeft p := by
    intro p hp hnp
    obtain ⟨c, hinc, hcl⟩ := (κ.g1_8.2 p hp).1
    refine ⟨hnp, ?_⟩
    rw [← σ.cells_at_offcut hnp hinc]
    exact hcell c hcl
  have hcr : ∀ p, σ.ClosedRight p → κ.ClosedRight p := by
    intro p hp
    rcases hp with hp | hp
    · exact κ.sigma_closedRight σ hc hp
    · by_contra hno
      have hnk : ¬κ.OnCut p := fun h => hno (Or.inl h)
      have hpp : κ.pointParity p = κ.leftValue := by
        apply zmod2_eq_of_ne_add_one
        intro h
        exact hno (Or.inr ⟨hnk, h⟩)
      have := hsl p ⟨hnk, hpp⟩
      exact zmod2_not_self_add_one _ (this.2.symm.trans hp.2)
  refine ⟨hcell, hsl, hcr, ?_, hon⟩
  intro p hp
  have h1 := hcr p (Or.inr hp)
  rcases h1 with h1 | h1
  · exfalso
    have := hon p h1 hp.1
    exact zmod2_not_self_add_one _ (this.2.symm.trans hp.2)
  · exact h1

end TwoEndedCut

end Planar

end Geometry

end Tile



end

-- source: Tile.Geometry.Planar.TwoEndedCutContact
section

namespace Tile

namespace Geometry

namespace Planar

namespace TwoEndedCut

variable (κ : TwoEndedCut)

/-- **G1.9 (germ adapter).** Let `p` be a cut point and `q` an off-cut neighbour.  Either flank
`c` (the left or the right cell of `p → q`) decides the strict side of `q`: `q` is strictly left
iff `πκ c = λκ`, and strictly right iff `πκ c = λκ + 1`. -/
theorem g1_9 {p q : Point} (_hp : κ.OnCut p) (hpq : UnitStep p q) (hq : ¬κ.OnCut q)
    (c : Cell) (hc : c = leftCell p q ∨ c = rightCell p q) :
    (κ.StrictLeft q ↔ κ.sideParity c = κ.leftValue) ∧
      (κ.StrictRight q ↔ κ.sideParity c = κ.leftValue + 1) := by
  have hinc : CellIncident q c := by
    have h1 := leftCell_incident hpq.symm
    have e1 : leftCell p q = rightCell q p := (leftCell_swap hpq.symm)
    have e2 : rightCell p q = leftCell q p := (leftCell_swap hpq).symm
    rcases hc with rfl | rfl
    · rw [e1]; exact h1.2
    · rw [e2]; exact h1.1
  have := κ.cells_at_offcut hq hinc
  rw [this]
  exact ⟨⟨fun h => h.2, fun h => ⟨hq, h⟩⟩, ⟨fun h => h.2, fun h => ⟨hq, h⟩⟩⟩

/-- **G1.14 (final entry).** A finite unit-step walk that starts on the cut and ends strictly left
has a last cut vertex `τ < n`; every later vertex is strictly left, and the edge `β_τ β_{τ+1}` is
not a cut edge. -/
theorem g1_14 (β : ℕ → Point) (n : ℕ) (hstep : ∀ i < n, UnitStep (β i) (β (i + 1)))
    (h0 : κ.OnCut (β 0)) (hn : κ.StrictLeft (β n)) :
    ∃ τ, τ < n ∧ κ.OnCut (β τ) ∧ (∀ i, i ≤ n → κ.OnCut (β i) → i ≤ τ) ∧
      (∀ j, τ < j → j ≤ n → κ.StrictLeft (β j)) ∧
      (∀ e : UnitEdge, e.Traverses (β τ) (β (τ + 1)) → ¬κ.isCutEdge e) := by
  classical
  have hex : ∃ i, i ≤ n ∧ κ.OnCut (β i) := ⟨0, Nat.zero_le _, h0⟩
  -- the greatest index: apply `Nat.findGreatest`
  let τ := Nat.findGreatest (fun i => κ.OnCut (β i)) n
  have hτ : κ.OnCut (β τ) := by
    have := Nat.findGreatest_spec (P := fun i => κ.OnCut (β i)) (Nat.zero_le n) h0
    exact this
  have hτn : τ ≤ n := Nat.findGreatest_le n
  have hτlt : τ < n := by
    rcases Nat.lt_or_ge τ n with h | h
    · exact h
    · exfalso
      have : τ = n := le_antisymm hτn h
      rw [this] at hτ
      exact hn.1 hτ
  have hgreat : ∀ i, i ≤ n → κ.OnCut (β i) → i ≤ τ := fun i hi hc => Nat.le_findGreatest hi hc
  have hafter : ∀ j, τ < j → j ≤ n → ¬κ.OnCut (β j) := by
    intro j hj hjn hc
    have := hgreat j hjn hc
    omega
  refine ⟨τ, hτlt, hτ, hgreat, ?_, ?_⟩
  · intro j hj hjn
    have hw := κ.pointParity_walk (fun i => β (τ + 1 + i)) (n - (τ + 1)) (fun i hi => by
        have := hstep (τ + 1 + i) (by omega)
        simpa [Nat.add_assoc] using this)
      (fun i hi => hafter (τ + 1 + i) (by omega) (by omega))
    have hwn := hw (n - (τ + 1)) le_rfl
    have hwj := hw (j - (τ + 1)) (by omega)
    simp only [show τ + 1 + (n - (τ + 1)) = n by omega, Nat.add_zero] at hwn
    simp only [show τ + 1 + (j - (τ + 1)) = j by omega, Nat.add_zero] at hwj
    exact ⟨hafter j hj hjn, by rw [hwj, ← hwn]; exact hn.2⟩
  · intro e he hc
    have := (κ.onCut_of_cutEdge he hc).2
    exact hafter (τ + 1) (by omega) (by omega) this

end TwoEndedCut

theorem zmod2_sum_ne (a b : ZMod 2) (h : a ≠ b) : a + b = 1 := by revert a b; decide

theorem zmod2_sum_eq (a b : ZMod 2) (h : a = b) : a + b = 0 := by revert a b; decide

theorem zmod2_swap (a b c d : ZMod 2) (h : a + b = c + d) : a + c = b + d := by
  revert a b c d; decide

namespace TwoEndedCut

variable (κ : TwoEndedCut)

theorem flank_sum (e : UnitEdge) :
    κ.sideParity e.flankHi + κ.sideParity e.flankLo = ind (κ.isCutEdge e) := by
  by_cases hc : κ.isCutEdge e
  · have h1 : ind (κ.isCutEdge e) = 1 := by unfold ind; rw [if_pos hc]
    rw [h1]
    exact zmod2_sum_ne _ _ ((κ.flank_parity_ne_iff e).mpr hc)
  · have h1 : ind (κ.isCutEdge e) = 0 := ind_false _ hc
    rw [h1]
    exact zmod2_sum_eq _ _ (κ.flank_parity_eq_of_not e hc)

/-- Across the edge leaving `p` in direction `d`, the sector of `d` and the next sector clockwise
are the two flanks. -/
theorem sector_sum (p : Point) (d : Direction 2) :
    ∃ e : UnitEdge, e.Traverses p (p + stepVector d) ∧
      κ.sideParity (sectorCell p d) + κ.sideParity (sectorCell p (turnRight d)) =
        ind (κ.isCutEdge e) := by
  obtain ⟨a, b⟩ := p
  rcases direction_cases d with rfl | rfl | rfl | rfl
  · refine ⟨.horizontal (a, b), ?_, ?_⟩
    · rw [stepVector_east]
      left
      simp [UnitEdge.base, UnitEdge.tip]
    · rw [turnRight_east, sectorCell_east, sectorCell_south]
      have := κ.flank_sum (.horizontal (a, b))
      simpa only [UnitEdge.flankHi, UnitEdge.flankLo] using this
  · refine ⟨.horizontal (a - 1, b), ?_, ?_⟩
    · rw [stepVector_west]
      right
      simp [UnitEdge.base, UnitEdge.tip, sub_eq_add_neg]
    · rw [turnRight_west, sectorCell_west, sectorCell_north]
      have := κ.flank_sum (.horizontal (a - 1, b))
      simp only [UnitEdge.flankHi, UnitEdge.flankLo] at this
      rw [add_comm]; exact this
  · refine ⟨.vertical (a, b), ?_, ?_⟩
    · rw [stepVector_north]
      left
      simp [UnitEdge.base, UnitEdge.tip]
    · rw [turnRight_north, sectorCell_north, sectorCell_east]
      have := κ.flank_sum (.vertical (a, b))
      simp only [UnitEdge.flankHi, UnitEdge.flankLo] at this
      rw [add_comm]; exact this
  · refine ⟨.vertical (a, b - 1), ?_, ?_⟩
    · rw [stepVector_south]
      right
      simp [UnitEdge.base, UnitEdge.tip, sub_eq_add_neg]
    · rw [turnRight_south, sectorCell_south, sectorCell_west]
      have := κ.flank_sum (.vertical (a, b - 1))
      simp only [UnitEdge.flankHi, UnitEdge.flankLo] at this
      exact this

/-- The sector parities around a cut point `cutPt k`: adjacent sectors differ exactly across the
incoming and outgoing cut edges. -/
theorem star_sectors {k : ℤ} {p : Point} (hk : κ.cutPt k = p) (d : Direction 2) :
    κ.sideParity (sectorCell p d) + κ.sideParity (sectorCell p (turnRight d)) =
      ind (p + stepVector d = κ.cutPt (k - 1) ∨ p + stepVector d = κ.cutPt (k + 1)) := by
  obtain ⟨e, he, h⟩ := κ.sector_sum p d
  rw [h]
  exact ind_congr (κ.isCutEdge_at_iff hk he)

end TwoEndedCut

theorem exists_sector {p : Point} {c : Cell} (hc : CellIncident p c) : ∃ d, sectorCell p d = c := by
  obtain ⟨a, b⟩ := p
  obtain ⟨x, y⟩ := c
  obtain ⟨h1, h2⟩ := hc
  simp only at h1 h2
  rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
  · exact ⟨east, sectorCell_east _ _⟩
  · exact ⟨south, sectorCell_south _ _⟩
  · exact ⟨north, sectorCell_north _ _⟩
  · exact ⟨west, sectorCell_west _ _⟩

theorem zmod2_cycle (s t : Direction 2 → ZMod 2)
    (h : ∀ d, s d + s (turnRight d) = t d + t (turnRight d)) (d d' : Direction 2) :
    s d + s d' = t d + t d' := by
  have hD : ∀ d, s d + t d = s (turnRight d) + t (turnRight d) := fun d =>
    zmod2_swap _ _ _ _ (h d)
  have hE : ∀ d, s d + t d = s east + t east := by
    intro d
    rcases direction_cases d with rfl | rfl | rfl | rfl
    · rfl
    · have h1 := hD east; have h2 := hD south
      rw [turnRight_east] at h1; rw [turnRight_south] at h2
      exact h2.symm.trans h1.symm
    · have h1 := hD east; have h2 := hD south; have h3 := hD west
      rw [turnRight_east] at h1; rw [turnRight_south] at h2; rw [turnRight_west] at h3
      exact h3.symm.trans (h2.symm.trans h1.symm)
    · have h1 := hD east
      rw [turnRight_east] at h1
      exact h1.symm
  have := zmod2_swap _ _ _ _ ((hE d).trans (hE d').symm)
  exact this

theorem zmod2_iff_left (x a y b : ZMod 2) (h : x + a = y + b) : (x = a ↔ y = b) := by
  revert x a y b; decide

theorem zmod2_iff_right (x a y b : ZMod 2) (h : x + a = y + b) : (x = a + 1 ↔ y = b + 1) := by
  revert x a y b; decide

namespace TwoEndedCut

variable (κ : TwoEndedCut)

theorem IsCutStep.unitStep {κ : TwoEndedCut} {p q : Point} (h : κ.IsCutStep p q) : UnitStep p q := by
  obtain ⟨k, rfl, rfl⟩ := h
  exact κ.cutPt_unitStep k

theorem onCut_of_step_right {u p : Point} (h : κ.IsCutStep u p) : κ.OnCut p := by
  obtain ⟨k, -, h⟩ := h
  exact ⟨k + 1, h⟩

theorem leftCell_in_incident {u p : Point} (h : UnitStep u p) : CellIncident p (leftCell u p) := by
  rw [leftCell_swap h.symm]
  exact (leftCell_incident h.symm).2

/-- Two cuts sharing the incoming and outgoing steps at `p` have the same sector pattern at `p`,
up to the calibrations. -/
theorem common_arc (σ : TwoEndedCut) {u p v : Point} (h1 : κ.IsCutStep u p)
    (h2 : κ.IsCutStep p v) (h3 : σ.IsCutStep u p) (h4 : σ.IsCutStep p v) (c : Cell)
    (hc : CellIncident p c) :
    κ.sideParity c + κ.leftValue = σ.sideParity c + σ.leftValue := by
  obtain ⟨kk, a1, a2, a3⟩ := κ.star_of_steps h1 h2
  obtain ⟨ks, b1, b2, b3⟩ := σ.star_of_steps h3 h4
  have hs : ∀ d, κ.sideParity (sectorCell p d) + κ.sideParity (sectorCell p (turnRight d)) =
      σ.sideParity (sectorCell p d) + σ.sideParity (sectorCell p (turnRight d)) := by
    intro d
    rw [κ.star_sectors a2, σ.star_sectors b2, a1, a3, b1, b3]
  obtain ⟨dc, hdc⟩ := exists_sector hc
  obtain ⟨dL, hdL⟩ := exists_sector (leftCell_in_incident h1.unitStep)
  have := zmod2_cycle (fun d => κ.sideParity (sectorCell p d))
    (fun d => σ.sideParity (sectorCell p d)) hs dc dL
  simp only [hdc, hdL] at this
  have e1 := (κ.g1_8.1 u p h1).1
  have e2 := (σ.g1_8.1 u p h3).1
  rw [e1, e2] at this
  exact this

/-- **G1.12 (common arc agreement).** If `u → p` and `p → v` are oriented cut steps of both `κ` and
`σ`, then at `p`: every incident cell has the same label for `κ` and `σ`; the strict-side labels
agree for neighbours off both cuts; and both flanks of every non-cut incident edge have the same
labels. -/
theorem g1_12 (σ : TwoEndedCut) {u p v : Point} (h1 : κ.IsCutStep u p) (h2 : κ.IsCutStep p v)
    (h3 : σ.IsCutStep u p) (h4 : σ.IsCutStep p v) :
    (∀ c, CellIncident p c → (κ.LeftCell c ↔ σ.LeftCell c) ∧ (κ.RightCell c ↔ σ.RightCell c)) ∧
    (∀ q, UnitStep p q → ¬κ.OnCut q → ¬σ.OnCut q →
      (κ.StrictLeft q ↔ σ.StrictLeft q) ∧ (κ.StrictRight q ↔ σ.StrictRight q)) ∧
    (∀ e : UnitEdge, (e.base = p ∨ e.tip = p) → ¬κ.isCutEdge e → ¬σ.isCutEdge e →
      ((κ.LeftCell e.flankLo ↔ σ.LeftCell e.flankLo) ∧ (κ.RightCell e.flankLo ↔ σ.RightCell e.flankLo)) ∧
      ((κ.LeftCell e.flankHi ↔ σ.LeftCell e.flankHi) ∧ (κ.RightCell e.flankHi ↔ σ.RightCell e.flankHi))) := by
  have hcell : ∀ c, CellIncident p c →
      (κ.LeftCell c ↔ σ.LeftCell c) ∧ (κ.RightCell c ↔ σ.RightCell c) := fun c hc =>
    ⟨zmod2_iff_left _ _ _ _ (κ.common_arc σ h1 h2 h3 h4 c hc),
      zmod2_iff_right _ _ _ _ (κ.common_arc σ h1 h2 h3 h4 c hc)⟩
  refine ⟨hcell, ?_, ?_⟩
  · intro q hpq hq1 hq2
    have hc := (leftCell_incident hpq).1
    have g1 := κ.g1_9 (κ.onCut_of_step_right h1) hpq hq1 _ (Or.inl rfl)
    have g2 := σ.g1_9 (σ.onCut_of_step_right h3) hpq hq2 _ (Or.inl rfl)
    obtain ⟨l, r⟩ := hcell _ hc
    exact ⟨g1.1.trans (l.trans g2.1.symm), g1.2.trans (r.trans g2.2.symm)⟩
  · intro e he _ _
    have hT : ∃ q, e.Traverses p q := by
      rcases he with he | he
      · exact ⟨e.tip, Or.inl ⟨he.symm, rfl⟩⟩
      · exact ⟨e.base, Or.inr ⟨he.symm, rfl⟩⟩
    obtain ⟨q, hq⟩ := hT
    have hi := (flank_incident hq).1
    exact ⟨hcell _ hi.1, hcell _ hi.2⟩

end TwoEndedCut

namespace TwoEndedCut

variable (κ : TwoEndedCut)

end TwoEndedCut

end Planar

end Geometry

end Tile



end

-- source: Tile.ATAM.FiniteRun
section

namespace Tile

namespace ATAM

namespace System

variable {d : ℕ} {Label : Type*} [DecidableEq Label]

namespace PlacementRun

/-- Forget explicit placement labels to recover ordinary finite production. -/
theorem toFiniteProduces (S : System d Label)
    {before finish : S.State} {placements : List S.Placement}
    (run : S.PlacementRun before placements finish) :
    S.FiniteProduces before finish := by
  induction run with
  | nil => exact Relation.ReflTransGen.refl
  | @cons before finish placement rest enabled tail ih =>
      exact (Relation.ReflTransGen.single
        (S.canAttach_oneStep before placement.position placement.tile enabled)).trans ih

/-- A run preserves its initial raw configuration. -/
theorem isSubconfiguration (S : System d Label)
    {before finish : S.State} {placements : List S.Placement}
    (run : S.PlacementRun before placements finish) :
    Configuration.IsSubconfiguration before.1 finish.1 := by
  induction run with
  | nil => exact Configuration.isSubconfiguration_refl _
  | @cons before finish placement rest enabled tail ih =>
      exact (S.canAttach_oneStep before placement.position placement.tile
        enabled).isSubconfiguration S |>.trans ih

end PlacementRun

end System

end ATAM

end Tile



end

-- source: Tile.ATAM.Replay
section

namespace Tile

namespace ATAM

/-- Common translation preserves a labeled positive replay step. -/
theorem PositiveRouteStep.translate {d : ℕ} {PortState : Type*}
    {law : Model.InteractionLaw PortState}
    {parent child : Geometry.Position d × TileType d PortState}
    (v : Geometry.Position d) (hstep : PositiveRouteStep law parent child) :
    PositiveRouteStep law
      (Geometry.Position.translate v parent.1, parent.2)
      (Geometry.Position.translate v child.1, child.2) := by
  rcases hstep with ⟨direction, hposition, hstrength⟩
  refine ⟨direction, ?_, hstrength⟩
  ext i
  have hi := congrFun hposition i
  simp only [Geometry.Position.translate_apply] at hi ⊢
  omega

namespace System

variable {d : ℕ} {Label : Type*} [DecidableEq Label]

/-- Exact-list form of `replayPositivePath`.  A collision-free positive-bond
route at temperature one produces the specified chronological placement list,
while retaining the endpoint and off-route equations used by later physical
protocols. -/
theorem placementRunPositivePath (S : System d Label)
    (htemperature : S.TemperatureOne) (current : S.State)
    (parent : Geometry.Position d × TileType d (GluePort Label))
    (tail : List (Geometry.Position d × TileType d (GluePort Label)))
    (hparent : current.1 parent.1 = some parent.2)
    (hchain : PositiveLabeledPath S.glue.interactionLaw parent tail)
    (hnodup : (tail.map Prod.fst).Nodup)
    (hinventory : ∀ node ∈ tail, node.2 ∈ S.tileSet)
    (hvacant : ∀ node ∈ tail,
      Configuration.Vacant current.1 node.1) :
    ∃ finish : S.State,
      S.PlacementRun current (tail.map (placementOfNode S)) finish ∧
        (∀ node ∈ tail, finish.1 node.1 = some node.2) ∧
          ∀ p, p ∉ tail.map Prod.fst → finish.1 p = current.1 p := by
  induction tail using List.rec generalizing current parent with
  | nil => exact ⟨current, PlacementRun.nil current, by simp, by simp⟩
  | cons child rest ih =>
      cases hchain with
      | cons hroute hchainRest =>
          have hchildFree : Configuration.Vacant current.1 child.1 :=
            hvacant child (by simp)
          have hchildInventory : child.2 ∈ S.tileSet :=
            hinventory child (by simp)
          have hattach : S.CanAttach current child.1 child.2 :=
            CanAttach.of_positiveRouteStep S htemperature current hparent
              hchildInventory hchildFree hroute
          let next := S.attachState current child.1 child.2 hattach
          have hchildAtNext : next.1 child.1 = some child.2 := by
            rw [S.attachState_val]
            exact Configuration.place_same current.1 child.1 child.2
          have hnodupParts : child.1 ∉ rest.map Prod.fst ∧
              (rest.map Prod.fst).Nodup := by
            simpa using (List.nodup_cons.mp hnodup)
          have hrestVacant : ∀ node ∈ rest,
              Configuration.Vacant next.1 node.1 := by
            intro node hnode
            have hne : node.1 ≠ child.1 := by
              intro heq
              apply hnodupParts.1
              exact List.mem_map.mpr ⟨node, hnode, heq⟩
            rw [S.attachState_val]
            unfold Configuration.Vacant
            rw [Configuration.place_of_ne current.1 child.2 hne]
            exact hvacant node (List.mem_cons_of_mem child hnode)
          have hrestInventory : ∀ node ∈ rest, node.2 ∈ S.tileSet := by
            intro node hnode
            exact hinventory node (List.mem_cons_of_mem child hnode)
          rcases ih next child hchildAtNext hchainRest hnodupParts.2
              hrestInventory hrestVacant with
            ⟨finish, hnextFinish, hrestPlaced, hrestUnchanged⟩
          have hnextSubFinish := hnextFinish.isSubconfiguration S
          refine ⟨finish, PlacementRun.cons hattach hnextFinish, ?_, ?_⟩
          · intro node hnode
            rcases List.mem_cons.mp hnode with hEq | hnode
            · subst node
              exact hnextSubFinish child.1 child.2 hchildAtNext
            · exact hrestPlaced node hnode
          · intro p hp
            have hpParts : p ≠ child.1 ∧ p ∉ rest.map Prod.fst := by
              simpa using hp
            calc
              finish.1 p = next.1 p := hrestUnchanged p hpParts.2
              _ = current.1 p := by
                rw [S.attachState_val]
                exact Configuration.place_of_ne current.1 child.2 hpParts.1

end System

end ATAM

end Tile



end

-- source: Tile.ATAM.Paths.Typed
section

namespace Tile

namespace ATAM

namespace Paths

open Geometry

variable {d : ℕ} {PortState : Type*}

namespace TypedWord

end TypedWord

namespace TypedPath

variable {law : Model.InteractionLaw PortState}

end TypedPath

namespace TypedWord

variable {law : Model.InteractionLaw PortState}

@[simp] theorem positions_append (w₁ w₂ : TypedWord d PortState) :
    positions (w₁ ++ w₂) = positions w₁ ++ positions w₂ := by
  simp [positions]

theorem mem_positions {w : TypedWord d PortState} {p : Position d} :
    p ∈ positions w ↔ ∃ n ∈ w, n.1 = p := by
  simp [positions]

/-- Translation preserves simplicity and positive steps. -/
theorem SimplePositive.translate {w : TypedWord d PortState}
    (h : SimplePositive law w) (v : Position d) :
    SimplePositive law (w.translate v) := by
  refine ⟨?_, ?_⟩
  · have hmap : positions (w.translate v) = (positions w).map (Position.translate v) := by
      simp [positions, TypedWord.translate, Function.comp_def]
    rw [hmap]
    exact h.1.map (Position.translate_injective v)
  · unfold TypedWord.translate
    rw [List.isChain_map]
    exact h.2.imp fun a b hab => hab.translate v

/-- Exact append criterion: two simple positive words concatenate to a simple positive
word iff their position sets are disjoint and the seam carries a positive step. -/
theorem simplePositive_append (w₁ w₂ : TypedWord d PortState) :
    SimplePositive law (w₁ ++ w₂) ↔
      SimplePositive law w₁ ∧ SimplePositive law w₂ ∧
        (∀ x ∈ positions w₁, ∀ y ∈ positions w₂, x ≠ y) ∧
          ∀ x ∈ w₁.getLast?, ∀ y ∈ w₂.head?, PositiveRouteStep law x y := by
  unfold SimplePositive
  rw [positions_append, List.nodup_append, List.isChain_append]
  constructor
  · rintro ⟨⟨h1, h2, hd⟩, c1, c2, hs⟩
    exact ⟨⟨h1, c1⟩, ⟨h2, c2⟩, hd, hs⟩
  · rintro ⟨⟨h1, c1⟩, ⟨h2, c2⟩, hd, hs⟩
    exact ⟨⟨h1, h2, hd⟩, c1, c2, hs⟩

end TypedWord

namespace TypedPath

variable {law : Model.InteractionLaw PortState}

theorem take_subset (P : TypedPath d law) (n : ℕ) (hn : 0 < n) :
    ∀ x ∈ (P.take n hn).nodes, x ∈ P.nodes :=
  fun _ hx => List.mem_of_mem_take hx

end TypedPath

namespace TypedRay

variable {law : Model.InteractionLaw PortState}

end TypedRay

/-- The core replay input `PositiveLabeledPath law parent tail` is exactly the chain
condition on `parent :: tail`. -/
theorem positiveLabeledPath_iff_isChain (law : Model.InteractionLaw PortState)
    (parent : Node d PortState) (tail : TypedWord d PortState) :
    PositiveLabeledPath law parent tail ↔
      (parent :: tail).IsChain (PositiveRouteStep law) := by
  induction tail generalizing parent with
  | nil =>
      exact ⟨fun _ => List.isChain_singleton parent, fun _ => .nil parent⟩
  | cons child rest ih =>
      rw [List.isChain_cons_cons, ← ih]
      constructor
      · intro h
        cases h with
        | cons hstep hrest => exact ⟨hstep, hrest⟩
      · rintro ⟨hstep, hrest⟩
        exact .cons hstep hrest

namespace Example

end Example

end Paths

end ATAM

end Tile



end

-- source: Tile.ATAM.Paths.Anchored
section

namespace Tile

namespace ATAM

namespace Paths

open Geometry

variable {d : ℕ} {Label : Type*} [DecidableEq Label]

/-- A nonempty prefix of an anchored path is anchored through the same parent (used for
first-height prefixes, PATH6). -/
theorem Anchored.take {S : System d Label} {α : S.State} {parent : Node d (GluePort Label)}
    {P : TypedPath d S.glue.interactionLaw} (h : Anchored S α parent P) (n : ℕ)
    (hn : 0 < n) : Anchored S α parent (P.take n hn) where
  parent_occupied := h.parent_occupied
  parent_step := by rw [TypedPath.take_head]; exact h.parent_step
  inventory := fun x hx => h.inventory x (P.take_subset n hn x hx)
  vacant := fun x hx => h.vacant x (P.take_subset n hn x hx)

/-- **PATH2 (finite).** At temperature one, a path anchored at a legal state `α` is
realised by an exact chronological `PlacementRun` from `α` whose placement list is the
node list of `P`.  The final state `β` satisfies `β = α ∪ asm P`: each node is placed with
its tile and every cell off `P` is unchanged. -/
theorem anchored_placementRun (S : System d Label) (htemperature : S.TemperatureOne)
    {α : S.State} {parent : Node d (GluePort Label)}
    {P : TypedPath d S.glue.interactionLaw} (h : Anchored S α parent P) :
    ∃ β : S.State,
      S.PlacementRun α (P.nodes.map (System.placementOfNode S)) β ∧
        S.FiniteProduces α β ∧
          (∀ n ∈ P.nodes, β.1 n.1 = some n.2) ∧
            ∀ p, p ∉ P.nodes.map Prod.fst → β.1 p = α.1 p := by
  have hchain : PositiveLabeledPath S.glue.interactionLaw parent P.nodes := by
    rw [positiveLabeledPath_iff_isChain, List.isChain_cons]
    refine ⟨?_, P.chain⟩
    intro y hy
    rw [List.head?_eq_head P.ne_nil, Option.mem_some_iff] at hy
    subst y
    exact h.parent_step
  rcases System.placementRunPositivePath S htemperature α parent P.nodes
      h.parent_occupied hchain P.nodup h.inventory h.vacant with
    ⟨β, hrun, hplaced, hoff⟩
  exact ⟨β, hrun, hrun.toFiniteProduces S, hplaced, hoff⟩

namespace RayAnchored

variable {S : System d Label} {α : S.State} {parent : Node d (GluePort Label)}
  {r : TypedRay d S.glue.interactionLaw}

end RayAnchored

/-- **PATH2 (ray).** At temperature one, a typed ray anchored at a legal state `α` gives
a genuine omega assembly sequence from `α`: stage `n` is `α` plus the first `n` ray nodes,
and the limit is exactly `α ∪ ray` (each ray node placed with its tile, every other cell
as in `α`).  In particular `α` omega-produces that limit. -/
theorem anchored_omegaRun (S : System d Label) (htemperature : S.TemperatureOne)
    {α : S.State} {parent : Node d (GluePort Label)}
    {r : TypedRay d S.glue.interactionLaw} (h : RayAnchored S α parent r) :
    ∃ run : S.OmegaSequence α,
      (∀ n, (∀ k < n, (run.state n).1 (r.node k).1 = some (r.node k).2) ∧
          ∀ p, (∀ k < n, (r.node k).1 ≠ p) → (run.state n).1 p = α.1 p) ∧
        S.OmegaProduces α (run.limitState S) ∧
          (∀ n, (run.limitState S).1 (r.node n).1 = some (r.node n).2) ∧
            ∀ p, (∀ n, (r.node n).1 ≠ p) → (run.limitState S).1 p = α.1 p := by
  let run := h.omegaSequence htemperature
  have hstage : ∀ n, RayAnchored.Stage S α r n (run.state n) :=
    fun n => (h.stages htemperature n).2
  refine ⟨run, fun n => ⟨(hstage n).placed, (hstage n).off⟩, ⟨run, rfl⟩, ?_, ?_⟩
  · intro n
    rw [System.OmegaSequence.limitState_val]
    exact run.stage_le_limitRaw S (n + 1) _ _ ((hstage (n + 1)).placed n (Nat.lt_succ_self n))
  · intro p hp
    rw [System.OmegaSequence.limitState_val]
    cases hα : α.1 p with
    | some t =>
        have h0 : (run.state 0).1 p = some t := by
          rw [(hstage 0).off p (fun k hk => absurd hk (Nat.not_lt_zero k))]
          exact hα
        exact run.stage_le_limitRaw S 0 p t h0
    | none =>
        cases hlim : run.limitRaw S p with
        | none => rfl
        | some t =>
            rcases (run.limitRaw_eq_some_iff S p t).mp hlim with ⟨n, hn⟩
            rw [(hstage n).off p (fun k _ => hp k), hα] at hn
            exact absurd hn (by simp)

namespace Example

end Example

end Paths

end ATAM

end Tile



end

-- source: Tile.ATAM.Paths.Pump
section

namespace Tile

namespace ATAM

namespace Paths

open Geometry

variable {d : ℕ} {PortState : Type*}

@[simp]
theorem Node.translate_zero (n : Node d PortState) : n.translate 0 = n := by
  ext <;> simp [Node.translate, Position.translate]

/-- Every index after `i` has the closed form of `TypedPath.pumpWord_eq`. -/
theorem pump_decomp {i j n : ℕ} (hij : i < j) (hn : i < n) :
    ∃ s r, r < j - i ∧ n = i + 1 + ((j - i) * s + r) :=
  ⟨(n - i - 1) / (j - i), (n - i - 1) % (j - i), Nat.mod_lt _ (by omega), by
    have := Nat.div_add_mod (n - i - 1) (j - i)
    omega⟩

/-- Rewriting a list index inside `getElem`. -/
theorem getElem_of_idx_eq {α : Type*} (l : List α) {a b : ℕ} (h : a = b) (ha : a < l.length) :
    l[a] = l[b]'(h ▸ ha) := by
  subst h
  rfl

namespace TypedPath

variable {law : Model.InteractionLaw PortState}

variable (P : TypedPath d law) (i j : ℕ) (hij : i < j) (hj : j < P.nodes.length)

theorem pumpWord_of_le {n : ℕ} (hn : n ≤ i) :
    P.pumpWord i j hij hj n = P.nodes[n]'(by omega) := by
  unfold pumpWord
  rw [dif_pos hn]

/-- Closed form of the pump word after `i`. -/
theorem pumpWord_eq (s r : ℕ) (hr : r < j - i) :
    P.pumpWord i j hij hj (i + 1 + ((j - i) * s + r)) =
      (P.nodes[i + 1 + r]'(by omega)).translate
        (s • P.pumpVector i j (by omega) hj) := by
  unfold pumpWord
  rw [dif_neg (by omega)]
  have hm : i + 1 + ((j - i) * s + r) - i - 1 = (j - i) * s + r := by omega
  have hmod : ((j - i) * s + r) % (j - i) = r := by
    rw [Nat.mul_add_mod]
    exact Nat.mod_eq_of_lt hr
  have hdiv : ((j - i) * s + r) / (j - i) = s := by
    rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt hr, Nat.add_zero]
  simp only [hm, hmod, hdiv]

/-- **PUMP1.** The pump word starts with `P[0..j]`. -/
theorem pumpWord_prefix {n : ℕ} (hn : n ≤ j) :
    P.pumpWord i j hij hj n = P.nodes[n]'(by omega) := by
  by_cases hni : n ≤ i
  · exact P.pumpWord_of_le i j hij hj hni
  · have h := P.pumpWord_eq i j hij hj 0 (n - i - 1) (by omega)
    have hidx : i + 1 + ((j - i) * 0 + (n - i - 1)) = n := by omega
    simp only [hidx, zero_nsmul, Node.translate_zero] at h
    rw [h]
    exact getElem_of_idx_eq _ (by omega) _

theorem pumpVector_add :
    Position.translate (P.pumpVector i j (by omega) hj) (P.nodes[i]'(by omega)).1 =
      (P.nodes[j]).1 := by
  unfold pumpVector Position.translate
  exact sub_add_cancel _ _

/-- **PUMP3 (positive seams).**  Suppose the original step `P_i → P_(i+1)` has direction
`e` (seen from the child) and `P_j` carries on face `e.opposite` the glue label of `P_i`.
Then every pump node has the tile type of a node of `P` (so lies in `U` whenever all tiles of
`P` do), and every consecutive pair of the pump word is an oriented positive core step. -/
theorem pumpWord_positive (U : Set (TileType d PortState)) (hU : ∀ n ∈ P.nodes, n.2 ∈ U)
    (e : Direction d)
    (hei : Position.translate e.step (P.nodes[i + 1]'(by omega)).1 = (P.nodes[i]'(by omega)).1)
    (hlab : (P.nodes[j]).2 e.opposite = (P.nodes[i]'(by omega)).2 e.opposite) :
    (∀ n, (P.pumpWord i j hij hj n).2 ∈ U) ∧
      ∀ n, PositiveRouteStep law (P.pumpWord i j hij hj n) (P.pumpWord i j hij hj (n + 1)) := by
  refine ⟨?_, ?_⟩
  · intro n
    unfold pumpWord
    split
    · exact hU _ (List.getElem_mem _)
    · rw [Node.translate_snd]
      exact hU _ (List.getElem_mem _)
  · intro n
    by_cases hnj : n < j
    · rw [P.pumpWord_prefix i j hij hj (Nat.le_of_lt hnj),
        P.pumpWord_prefix i j hij hj (Nat.succ_le_of_lt hnj)]
      exact P.chain.getElem n (by omega)
    · rcases pump_decomp hij (show i < n by omega) with ⟨s, r, hr, rfl⟩
      by_cases hr1 : r + 1 < j - i
      · have hidx : i + 1 + ((j - i) * s + r) + 1 = i + 1 + ((j - i) * s + (r + 1)) := by
          omega
        rw [hidx, P.pumpWord_eq i j hij hj s r hr, P.pumpWord_eq i j hij hj s (r + 1) hr1]
        have hstep := P.chain.getElem (i + 1 + r) (by omega)
        exact hstep.translate _
      · have hrd : r = j - i - 1 := by omega
        have hidx : i + 1 + ((j - i) * s + r) + 1 = i + 1 + ((j - i) * (s + 1) + 0) := by
          rw [Nat.mul_succ]
          omega
        rw [hidx, P.pumpWord_eq i j hij hj s r hr,
          P.pumpWord_eq i j hij hj (s + 1) 0 (by omega)]
        have hjidx : (P.nodes[i + 1 + r]'(by omega)) = P.nodes[j] :=
          getElem_of_idx_eq _ (by omega) _
        rw [hjidx]
        rcases P.chain.getElem i (by omega) with ⟨e', he', hpos⟩
        have hee : e' = e := by
          apply Direction.step_injective
          have h1 : Position.translate e'.step (P.nodes[i + 1]'(by omega)).1 =
              Position.translate e.step (P.nodes[i + 1]'(by omega)).1 := by
            simpa [Nat.add_zero] using he'.trans hei.symm
          unfold Position.translate at h1
          exact add_right_cancel h1
        subst hee
        refine ⟨e', ?_, ?_⟩
        · simp only [Node.translate, Nat.add_zero]
          rw [Position.translate_commute, hei, succ_nsmul,
            ← Position.translate_translate, P.pumpVector_add i j hij hj]
        · simp only [Node.translate_snd, Nat.add_zero]
          unfold bondStrength at hpos ⊢
          rw [hlab]
          simpa using hpos

end TypedPath

variable {Label : Type*} [DecidableEq Label]

namespace TypedPath

/-- **PUMP4 (maximal prefix or ray).**  At temperature one let `P` be seed-anchored through
`parent`, with the PUMP3 seam data at `i < j`.  Let `q` be the pump word.  Either

* there is a least index `r` with `q_r` on the seed or at an earlier position of `q`; then
  `j < r`, the simple seed-avoiding prefixes are exactly `q[0..r')` with `r' ≤ r`,
  `Q = q[0..r)` is a seed-anchored typed path realised by an exact `PlacementRun` from the
  seed state (placing `Q`, nothing else), and `q_r` lies on the seed or on `Q`; or
* no such index exists: every prefix is simple and seed-avoiding, `q` is the node sequence of
  a seed-anchored typed ray, and the seed omega-produces exactly seed ∪ q. -/
theorem pumpWord_maximalPrefixOrRay (S : System d Label) (htemperature : S.TemperatureOne)
    {parent : Node d (GluePort Label)} (P : TypedPath d S.glue.interactionLaw)
    (hP : SeedAnchored S parent P) (i j : ℕ) (hij : i < j) (hj : j < P.nodes.length)
    (e : Direction d)
    (hei : Position.translate e.step (P.nodes[i + 1]'(by omega)).1 = (P.nodes[i]'(by omega)).1)
    (hlab : (P.nodes[j]).2 e.opposite = (P.nodes[i]'(by omega)).2 e.opposite) :
    (∃ r, j < r ∧
        ((P.pumpWord i j hij hj r).1 ∈ S.seed.support ∨
          ∃ s < r, (P.pumpWord i j hij hj s).1 = (P.pumpWord i j hij hj r).1) ∧
        (∀ s < r, (P.pumpWord i j hij hj s).1 ∉ S.seed.support ∧
          ∀ s' < s, (P.pumpWord i j hij hj s').1 ≠ (P.pumpWord i j hij hj s).1) ∧
        (∀ r', PrefixSimpleAvoiding S.seed (P.pumpWord i j hij hj) r' ↔ r' ≤ r) ∧
        ∃ Q : TypedPath d S.glue.interactionLaw,
          Q.nodes = (List.range r).map (P.pumpWord i j hij hj) ∧ SeedAnchored S parent Q ∧
          (∃ β : S.State,
            S.PlacementRun S.seedState (Q.nodes.map (System.placementOfNode S)) β ∧
              (∀ n ∈ Q.nodes, β.1 n.1 = some n.2) ∧
              ∀ p, p ∉ Q.nodes.map Prod.fst → β.1 p = S.seed p) ∧
          ((P.pumpWord i j hij hj r).1 ∈ S.seed.support ∨
            (P.pumpWord i j hij hj r).1 ∈ TypedWord.positions Q.nodes)) ∨
      ((∀ r', PrefixSimpleAvoiding S.seed (P.pumpWord i j hij hj) r') ∧
        ∃ R : TypedRay d S.glue.interactionLaw,
          R.node = P.pumpWord i j hij hj ∧ RayAnchored S S.seedState parent R ∧
          ∃ β : S.State, S.OmegaProduces S.seedState β ∧
            (∀ n, β.1 (P.pumpWord i j hij hj n).1 = some (P.pumpWord i j hij hj n).2) ∧
            ∀ p, (∀ n, (P.pumpWord i j hij hj n).1 ≠ p) → β.1 p = S.seed p) := by
  classical
  set q := P.pumpWord i j hij hj with hqdef
  obtain ⟨hinv, hstep⟩ := P.pumpWord_positive i j hij hj S.tileSet hP.inventory e hei hlab
  have hvacseed : ∀ {x : Position d}, Configuration.Vacant S.seed x ↔ x ∉ S.seed.support := by
    intro x
    simp [Configuration.Vacant, Configuration.support]
  let Bad : ℕ → Prop := fun r => (q r).1 ∈ S.seed.support ∨ ∃ s < r, (q s).1 = (q r).1
  have hgood_le : ∀ n, n ≤ j → ¬ Bad n := by
    intro n hn hbad
    have hqn : q n = P.nodes[n]'(by omega) := P.pumpWord_prefix i j hij hj hn
    rcases hbad with hseed | ⟨s, hs, hpos⟩
    · have := hP.vacant _ (List.getElem_mem (show n < P.nodes.length by omega))
      rw [hqn] at hseed
      exact (hvacseed.mp this) hseed
    · have hqs : q s = P.nodes[s]'(by omega) := P.pumpWord_prefix i j hij hj (by omega)
      rw [hqn, hqs] at hpos
      have hinj := (List.Nodup.getElem_inj_iff P.nodup (i := s) (j := n)
        (hi := by simp; omega) (hj := by simp; omega)).mp (by simpa using hpos)
      omega
  -- prefixes below a good index are simple and seed-avoiding
  have hok_of : ∀ r', (∀ s < r', ¬ Bad s) → PrefixSimpleAvoiding S.seed q r' := by
    intro r' hgood
    refine ⟨fun k hk => hvacseed.mpr fun h => hgood k hk (Or.inl h), ?_⟩
    intro k₁ hk₁ k₂ hk₂ heq
    rcases lt_trichotomy k₁ k₂ with hlt | heq' | hgt
    · exact absurd (Or.inr ⟨k₁, hlt, heq⟩) (hgood k₂ hk₂)
    · exact heq'
    · exact absurd (Or.inr ⟨k₂, hgt, heq.symm⟩) (hgood k₁ hk₁)
  have hq0 : q 0 = P.head := by
    rw [hqdef, P.pumpWord_prefix i j hij hj (Nat.zero_le j), TypedPath.head_eq_getElem]
  by_cases hex : ∃ r, Bad r
  · left
    let r := Nat.find hex
    have hr : Bad r := Nat.find_spec hex
    have hmin : ∀ s < r, ¬ Bad s := fun s hs => Nat.find_min hex hs
    have hjr : j < r := by
      by_contra hcon
      exact hgood_le r (by omega) hr
    have hokr : PrefixSimpleAvoiding S.seed q r := hok_of r hmin
    have hiff : ∀ r', PrefixSimpleAvoiding S.seed q r' ↔ r' ≤ r := by
      intro r'
      constructor
      · intro hok
        by_contra hcon
        rcases hr with hseed | ⟨s, hs, hpos⟩
        · exact hvacseed.mp (hok.1 r (by omega)) hseed
        · have := hok.2 s (by omega) r (by omega) hpos
          omega
      · intro hle
        exact hok_of r' fun s hs => hmin s (by omega)
    have hrpos : 0 < r := by omega
    let Q : TypedPath d S.glue.interactionLaw :=
      { nodes := (List.range r).map q
        ne_nil := by simp; omega
        simple := by
          refine ⟨?_, ?_⟩
          · have : TypedWord.positions ((List.range r).map q) =
                (List.range r).map (fun k => (q k).1) := by
              simp [TypedWord.positions, Function.comp_def]
            rw [this]
            refine List.Nodup.map_on ?_ List.nodup_range
            intro x hx y hy hxy
            exact hokr.2 x (List.mem_range.mp hx) y (List.mem_range.mp hy) hxy
          · rw [List.isChain_iff_getElem]
            intro k hk
            simp only [List.getElem_map, List.getElem_range]
            exact hstep k }
    have hQnodes : Q.nodes = (List.range r).map q := rfl
    have hQhead : Q.head = P.head := by
      rw [TypedPath.head_eq_getElem]
      simp only [hQnodes, List.getElem_map, List.getElem_range]
      exact hq0
    have hQanch : SeedAnchored S parent Q :=
      { parent_occupied := hP.parent_occupied
        parent_step := by rw [hQhead]; exact hP.parent_step
        inventory := by
          intro n hn
          rw [hQnodes, List.mem_map] at hn
          rcases hn with ⟨k, _, rfl⟩
          exact hinv k
        vacant := by
          intro n hn
          rw [hQnodes, List.mem_map] at hn
          rcases hn with ⟨k, hk, rfl⟩
          exact hokr.1 k (List.mem_range.mp hk) }
    refine ⟨r, hjr, hr, ?_, hiff, Q, rfl, hQanch, ?_, ?_⟩
    · intro s hs
      refine ⟨fun h => hmin s hs (Or.inl h), fun s' hs' h => hmin s hs (Or.inr ⟨s', hs', h⟩)⟩
    · rcases anchored_placementRun S htemperature hQanch with ⟨β, hrun, _, hplaced, hoff⟩
      exact ⟨β, hrun, hplaced, hoff⟩
    · rcases hr with hseed | ⟨s, hs, hpos⟩
      · exact Or.inl hseed
      · refine Or.inr (TypedWord.mem_positions.mpr ⟨q s, ?_, hpos⟩)
        rw [hQnodes]
        exact List.mem_map.mpr ⟨s, List.mem_range.mpr hs, rfl⟩
  · right
    have hgood : ∀ s, ¬ Bad s := fun s hs => hex ⟨s, hs⟩
    have hall : ∀ r', PrefixSimpleAvoiding S.seed q r' := fun r' => hok_of r' fun s _ => hgood s
    let R : TypedRay d S.glue.interactionLaw :=
      { node := q
        injective := by
          intro m n hmn
          exact (hall (max m n + 1)).2 m (by omega) n (by omega) hmn
        step := hstep }
    have hRanch : RayAnchored S S.seedState parent R :=
      { parent_occupied := hP.parent_occupied
        parent_step := by
          change PositiveRouteStep _ parent (q 0)
          rw [hq0]
          exact hP.parent_step
        inventory := hinv
        vacant := fun n => (hall (n + 1)).1 n (by omega) }
    refine ⟨hall, R, rfl, hRanch, ?_⟩
    rcases anchored_omegaRun S htemperature hRanch with ⟨run, _, hprod, hplaced, hoff⟩
    exact ⟨_, hprod, hplaced, hoff⟩

end TypedPath

namespace Example

end Example

end Paths

end ATAM

end Tile



end

-- source: Tile.ATAM.Paths.PumpCertificate
section

namespace Tile

namespace ATAM

namespace Paths

open Geometry

variable {d : ℕ} {PortState : Type*} {law : Model.InteractionLaw PortState}

namespace TypedPath

section Blocks

variable (P : TypedPath d law) (i j : ℕ) (hij : i < j) (hj : j < P.nodes.length)

end Blocks

variable {Label : Type*} [DecidableEq Label]

/-- **B3 (pump certificate).**  Copy separation turns the pump word into the full
seed-anchored typed ray with its exact omega limit. -/
theorem pumpCertificate_ray (S : System d Label) (htemperature : S.TemperatureOne)
    {parent : Node d (GluePort Label)} (P : TypedPath d S.glue.interactionLaw)
    (hP : SeedAnchored S parent P) (i j : ℕ) (hij : i < j) (hj : j < P.nodes.length)
    (e : Direction d)
    (hei : Position.translate e.step (P.nodes[i + 1]'(by omega)).1 = (P.nodes[i]'(by omega)).1)
    (hlab : (P.nodes[j]).2 e.opposite = (P.nodes[i]'(by omega)).2 e.opposite)
    (hcopies : ∀ c c', c < c' →
      Disjoint (P.pumpBlock i j hij hj c) (P.pumpBlock i j hij hj c'))
    (hseed : ∀ c, 1 ≤ c → Disjoint (P.pumpBlock i j hij hj c) S.seed.support)
    (hret : ∀ c, 1 ≤ c → Disjoint (P.pumpBlock i j hij hj c) (P.pumpRetained i j hij hj)) :
    ∃ R : TypedRay d S.glue.interactionLaw,
      R.node = P.pumpWord i j hij hj ∧ RayAnchored S S.seedState parent R ∧
        ∃ β : S.State, S.OmegaProduces S.seedState β ∧
          (∀ n, β.1 (P.pumpWord i j hij hj n).1 = some (P.pumpWord i j hij hj n).2) ∧
          ∀ x, (∀ n, (P.pumpWord i j hij hj n).1 ≠ x) → β.1 x = S.seed x := by
  rcases P.pumpWord_maximalPrefixOrRay S htemperature hP i j hij hj e hei hlab with
    ⟨r, hjr, hbad, -⟩ | ⟨-, hray⟩
  · exfalso
    obtain ⟨c, ρ, hρ, rfl⟩ := pump_decomp hij (show i < r by omega)
    have hc : 1 ≤ c := by
      rcases Nat.eq_zero_or_pos c with rfl | hc
      · omega
      · exact hc
    have hrB : (P.pumpWord i j hij hj (i + 1 + ((j - i) * c + ρ))).1 ∈
        P.pumpBlock i j hij hj c := ⟨ρ, hρ, rfl⟩
    rcases hbad with hs | ⟨s, hsr, hpos⟩
    · exact Set.disjoint_left.1 (hseed c hc) hrB hs
    · by_cases hsi : s ≤ i
      · exact Set.disjoint_left.1 (hret c hc) hrB ⟨s, hsi, hpos⟩
      · obtain ⟨c', ρ', hρ', rfl⟩ := pump_decomp hij (show i < s by omega)
        have hsB : (P.pumpWord i j hij hj (i + 1 + ((j - i) * c + ρ))).1 ∈
            P.pumpBlock i j hij hj c' := ⟨ρ', hρ', hpos⟩
        rcases lt_trichotomy c' c with hlt | heq | hgt
        · exact Set.disjoint_left.1 (hcopies c' c hlt) hsB hrB
        · subst heq
          -- same copy: equal translates force equal positions of `P`
          rw [P.pumpWord_eq i j hij hj c' ρ' hρ', P.pumpWord_eq i j hij hj c' ρ hρ] at hpos
          simp only [Node.translate, Position.translate] at hpos
          have hpe : (P.nodes[i + 1 + ρ']'(by omega)).1 = (P.nodes[i + 1 + ρ]'(by omega)).1 :=
            add_left_cancel hpos
          have hinj := (List.Nodup.getElem_inj_iff P.nodup (i := i + 1 + ρ') (j := i + 1 + ρ)
            (hi := by simp; omega) (hj := by simp; omega)).mp (by simpa using hpe)
          omega
        · -- `s < r` with `c < c'` is impossible
          have : (j - i) * c + ρ < (j - i) * c' + ρ' := by
            have : (j - i) * (c + 1) ≤ (j - i) * c' := Nat.mul_le_mul_left _ hgt
            rw [Nat.mul_succ] at this
            omega
          omega
  · obtain ⟨R, hR, hanch, β, hβ, hon, hoff⟩ := hray
    exact ⟨R, hR, hanch, β, hβ, hon, hoff⟩

end TypedPath

namespace Example

open TypedPath

end Example

end Paths

end ATAM

end Tile



end

-- source: Tile.MRW20.Definitions
section

namespace Tile

namespace MRW20

open Geometry ATAM ATAM.Paths ATAM.Paths.TypedWord

variable {d : ℕ} {Label : Type*} [DecidableEq Label]

/-- **B7 (i), finite target.**  If every typed occurrence of `P` occurs in `Q`, a conflict
with `P` is a conflict with `Q`; the witness state is unchanged. -/
theorem conflict_of_subword {β : Configuration (Position d) (TileType d (GluePort Label))}
    {w w' : TypedWord d (GluePort Label)} (hsub : ∀ n ∈ w, n ∈ w') (hc : Conflict β w) :
    Conflict β w' := by
  rcases hc with ⟨n, hn, t, ht, hne⟩
  exact ⟨n, hsub n hn, t, ht, hne⟩

theorem fragilePath_of_subword (S : System d Label)
    {P Q : TypedPath d S.glue.interactionLaw} (hsub : ∀ n ∈ P.nodes, n ∈ Q.nodes)
    {β : S.State} (hβ : S.FiniteProduces S.seedState β) (hc : Conflict β.1 P.nodes) :
    Conflict β.1 Q.nodes ∧ FragilePath S Q :=
  ⟨conflict_of_subword hsub hc, β, hβ, conflict_of_subword hsub hc⟩

namespace Example

open ATAM.Paths.Example

end Example

end MRW20

end Tile



end

-- source: Tile.MRW20.Visibility
section

namespace Tile

namespace MRW20

open Geometry Geometry.Planar ATAM ATAM.Paths

variable {Label : Type*}

/-- A nonempty prefix of a producible path is producible. -/
theorem ProduciblePath.take {d : ℕ} [DecidableEq Label] {S : System d Label} {P : TypedPath d S.glue.interactionLaw}
    (hP : ProduciblePath S P) (n : ℕ) (hn : 0 < n) : ProduciblePath S (P.take n hn) := by
  obtain ⟨parent, h⟩ := hP
  exact ⟨parent, h.take n hn⟩

section Accessors

variable {d : ℕ} {PortState : Type*} {law : Model.InteractionLaw PortState}

theorem pathPos_zero (P : TypedPath d law) : pathPos P 0 = P.head.1 := by
  rw [pathPos_eq_getElem P P.nodes_length_pos, P.head_eq_getElem]

end Accessors

section Planar

variable {law : Model.InteractionLaw (GluePort Label)}

end Planar

section Obstacles

variable [DecidableEq Label] (S : System 2 Label)

/-- Every segment of `O(P,σ)` joins grid-adjacent positions. -/
theorem obstacles_adjacent (P : TypedPath 2 S.glue.interactionLaw) :
    ∀ s ∈ obstacles S P, Adjacent s.1 s.2 := by
  rintro s ((hs | hs) | hs)
  · exact (positionPath P).adjacent_of_mem_bonds hs
  · exact hs.1
  · exact hs.2.1

end Obstacles

section Micro

variable (L : LatticePath 2) {a b : ℕ} (hab : a ≤ b) (hb : b + 1 < L.vertices.length)

variable {L hab hb}

variable {d0 d1 : AxisSign}
  {hv0 : VisibleFrom (pathObstacles L) ⟨1, d0⟩ (L.vertexAt a) (L.vertexAt (a + 1))}
  {hv1 : VisibleFrom (pathObstacles L) ⟨1, d1⟩ (L.vertexAt b) (L.vertexAt (b + 1))}
  {hnd : a = b → d0 ≠ d1}

end Micro

section Escape

end Escape

section Lemma23

variable [DecidableEq Label] (S : System 2 Label)

end Lemma23

end MRW20

end Tile



end

-- source: Tile.MRW20.Shield
section

namespace Tile

namespace MRW20

open Geometry Geometry.Planar ATAM ATAM.Paths

variable {Label : Type*} [DecidableEq Label]

namespace IsShield

variable {S : System 2 Label} {P : TypedPath 2 S.glue.interactionLaw} {i j k : ℕ}

end IsShield

section Prefix

variable {law : Model.InteractionLaw (GluePort Label)}

end Prefix

section PrefixSystem

variable {S : System 2 Label}

/-- **Row 17, pump part.**  The pump word of a prefix through `j` is that of the path, so
pumping of the prefix at `(i, j)` is pumping of the path at `(i, j)`. -/
theorem pumpsAt_of_take (P : TypedPath 2 S.glue.interactionLaw) {m : ℕ} (hm : 0 < m)
    {i j : ℕ} (hij : i < j) (hjm : j < (P.take m hm).nodes.length) :
    PumpsAt S (P.take m hm) i j hij hjm →
      PumpsAt S P i j hij (by simp at hjm; omega) := by
  rintro ⟨parent, Q, hQ, hanch⟩
  refine ⟨parent, Q, ?_, hanch⟩
  rw [hQ]
  funext n
  simp only [TypedPath.pumpWord, TypedPath.pumpVector, TypedPath.take_nodes, List.getElem_take]

/-- **Row 17, pump part.**  A pumpable prefix makes the path pumpable. -/
theorem pumpable_of_take (P : TypedPath 2 S.glue.interactionLaw) {m : ℕ} (hm : 0 < m) :
    Pumpable S (P.take m hm) → Pumpable S P := by
  rintro ⟨i, j, hij, hj, hp⟩
  exact ⟨i, j, hij, _, pumpsAt_of_take P hm hij hj hp⟩

/-- **Row 17, fragility part.**  A fragile prefix makes the path fragile (the same finitely
produced witness state, B7 (i)). -/
theorem fragilePath_of_take (P : TypedPath 2 S.glue.interactionLaw) {m : ℕ} (hm : 0 < m) :
    FragilePath S (P.take m hm) → FragilePath S P := by
  rintro ⟨β, hβ, hc⟩
  exact (fragilePath_of_subword S (P.take_subset m hm) hβ hc).2

/-- **Row 17 — prefix WLOG** (mrw. 724–751).  For a shield `(i, j, k)` of a producible `P`, the prefix
`Q = P_{0..k+1}` is producible, `(i, j, k)` is a shield of `Q`, the last glue of `Q` is
glue `k`, and pumping of `Q` at `(i, j)`, pumpability of `Q` and fragility of `Q` lift to `P`. -/
theorem shield_prefix_wlog {P : TypedPath 2 S.glue.interactionLaw} {i j k : ℕ}
    (hP : ProduciblePath S P) (h : IsShield S P i j k) :
    ProduciblePath S (P.take (k + 2) (by omega)) ∧
      IsShield S (P.take (k + 2) (by omega)) i j k ∧
      (P.take (k + 2) (by omega)).nodes.length - 2 = k ∧
      (∀ (hij : i < j) (hj : j < (P.take (k + 2) (by omega)).nodes.length),
        PumpsAt S (P.take (k + 2) (by omega)) i j hij hj →
          PumpsAt S P i j hij (by simp at hj; omega)) ∧
      (Pumpable S (P.take (k + 2) (by omega)) → Pumpable S P) ∧
      (FragilePath S (P.take (k + 2) (by omega)) → FragilePath S P) :=
  ⟨hP.take _ _, h.take, take_last_glue P h.lt_len, fun hij hj => pumpsAt_of_take P _ hij hj,
    pumpable_of_take P _, fragilePath_of_take P _⟩

end PrefixSystem

end MRW20

end Tile



end

-- source: Tile.MRW20.Route.Candidate
section

namespace Tile

namespace MRW20

namespace Route

open Geometry Geometry.Planar ATAM ATAM.Paths

variable {Label : Type*} [DecidableEq Label]

section Graph

variable {law : Model.InteractionLaw (GluePort Label)} (P : TypedPath 2 law) (i j k : ℕ)

variable {P i j k}

end Graph

section Words

end Words

section Admissible

variable {S : System 2 Label} {P : TypedPath 2 S.glue.interactionLaw} {i j k : ℕ}

theorem qStar_eq_cons (h : IsShield S P i j k) : qStar h = pathPos P i :: route h := by
  obtain ⟨rest, hr⟩ := eq_cons_cons_of_take (qStar_admissible h).firstTwo
  unfold route; rw [hr]; rfl

/-- `r_0 = pos(P_{i+1})`. -/
theorem route_head (h : IsShield S P i j k) : ∃ rest, route h = pathPos P (i + 1) :: rest := by
  obtain ⟨rest, hr⟩ := eq_cons_cons_of_take (qStar_admissible h).firstTwo
  exact ⟨rest, by unfold route; rw [hr]; rfl⟩

theorem route_ne_nil (h : IsShield S P i j k) : route h ≠ [] := by
  obtain ⟨rest, hr⟩ := route_head h
  rw [hr]; exact List.cons_ne_nil _ _

end Admissible

section Deg

variable {law : Model.InteractionLaw (GluePort Label)}

variable {P : TypedPath 2 law} {i j k : ℕ} {r : List (Position 2)}

end Deg

section Cut

variable {S : System 2 Label} {P : TypedPath 2 S.glue.interactionLaw} {i j k : ℕ}

theorem cutRoute_prefix (h : IsShield S P i j k) : cutRoute h <+: route h := normalize_prefix

theorem cutRoute_ne_nil (h : IsShield S P i j k) : cutRoute h ≠ [] :=
  normalize_ne_nil (route_ne_nil h)

/-- `r̂_0 = pos(P_{i+1})`. -/
theorem cutRoute_head (h : IsShield S P i j k) : ∃ rest, cutRoute h = pathPos P (i + 1) :: rest := by
  obtain ⟨rest, hr⟩ := route_head h
  obtain ⟨t, ht⟩ := cutRoute_prefix h
  rw [hr] at ht
  match hc : cutRoute h, ht with
  | [], _ => exact absurd hc (cutRoute_ne_nil h)
  | x :: rest', ht => simp at ht; exact ⟨rest', by rw [ht.1]⟩

end Cut

end Route

end MRW20

end Tile



end

-- source: Tile.MRW20.Workspace
section

namespace Tile

namespace MRW20

open Geometry Geometry.Planar ATAM ATAM.Paths

variable {Label : Type*} [DecidableEq Label]

/-- Two unit segments through a common micro point share an endpoint. -/
theorem segPt_share {A B C D : Position 2} (hAB : Adjacent A B) (hCD : Adjacent C D) {k l : ℕ}
    (hk : k ≤ 4) (hl : l ≤ 4) (e : segPt A B k = segPt C D l) :
    A = C ∨ A = D ∨ B = C ∨ B = D := by
  have key : (A 0 = C 0 ∧ A 1 = C 1) ∨ (A 0 = D 0 ∧ A 1 = D 1) ∨ (B 0 = C 0 ∧ B 1 = C 1) ∨
      (B 0 = D 0 ∧ B 1 = D 1) := by
    rcases segPt_cases hAB with ⟨a0, a1, ea⟩ | ⟨a0, a1, ea⟩ | ⟨a0, a1, ea⟩ | ⟨a0, a1, ea⟩ <;>
      rcases segPt_cases hCD with ⟨c0, c1, ec⟩ | ⟨c0, c1, ec⟩ | ⟨c0, c1, ec⟩ | ⟨c0, c1, ec⟩ <;>
      rw [ea, ec] at e <;> simp only [Prod.mk.injEq] at e <;> omega
  rcases key with ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩
  · exact Or.inl (position2_ext h0 h1)
  · exact Or.inr (Or.inl (position2_ext h0 h1))
  · exact Or.inr (Or.inr (Or.inl (position2_ext h0 h1)))
  · exact Or.inr (Or.inr (Or.inr (position2_ext h0 h1)))

/-- Two different unit segments from a common endpoint `A` meet only at `A`. -/
theorem segPt_fan {A B C : Position 2} (hAB : Adjacent A B) (hAC : Adjacent A C) (hBC : B ≠ C)
    {k l : ℕ} (hk : k ≤ 4) (hl : l ≤ 4) (e : segPt A B k = segPt A C l) : k = 0 := by
  have hBC' : ¬(B 0 = C 0 ∧ B 1 = C 1) := fun h => hBC (position2_ext h.1 h.2)
  rcases segPt_cases hAB with ⟨a0, a1, ea⟩ | ⟨a0, a1, ea⟩ | ⟨a0, a1, ea⟩ | ⟨a0, a1, ea⟩ <;>
    rcases segPt_cases hAC with ⟨c0, c1, ec⟩ | ⟨c0, c1, ec⟩ | ⟨c0, c1, ec⟩ | ⟨c0, c1, ec⟩ <;>
    rw [ea, ec] at e <;> simp only [Prod.mk.injEq] at e <;> omega

/-- A micro-walk point with index in `[4a + 2, 4b + 2]` is a cut point of the glue cut. -/
theorem glueCut_onCut_core {L : LatticePath 2} {a b : ℕ} {hab : a ≤ b}
    {hb : b + 1 < L.vertices.length} {d0 d1 : AxisSign}
    {hv0 : VisibleFrom (pathObstacles L) ⟨1, d0⟩ (L.vertexAt a) (L.vertexAt (a + 1))}
    {hv1 : VisibleFrom (pathObstacles L) ⟨1, d1⟩ (L.vertexAt b) (L.vertexAt (b + 1))}
    {hnd : a = b → d0 ≠ d1} {t : ℕ} (h1 : 4 * a + 2 ≤ t) (h2 : t ≤ 4 * b + 2) :
    (glueCut L hab hb d0 d1 hv0 hv1 hnd).OnCut (MicroPath.pt (microWalk L) t) := by
  refine ⟨((t - (4 * a + 2) : ℕ) : ℤ), ?_⟩
  rw [TwoEndedCut.cutPt_nat (by rw [glueCut_m]; omega)]
  show MicroPath.pt (glueCore L hab hb) _ = _
  rw [glueCore_pt L hab hb (by omega)]
  congr 1
  omega

section Claim32

variable {S : System 2 Label} {P : TypedPath 2 S.glue.interactionLaw} {i j k : ℕ}

/-- **Row 18 — Claim 3.2** (mrw. 796–814; SL2/G1.0).  The cut `c` of the shield is a simple
two-ended curve (`cutPt` injective, mixed tails south/north), every micro point is on `c`,
strictly left or strictly right of it (and not both), each side is connected (cells of equal
side parity are joined by a dual walk avoiding `c`, G1.10) and both sides are nonempty.  The
real-plane Jordan statement of the paper (Theorem B.3) is replaced by this finite parity form. -/
theorem IsShield.claim32 (h : IsShield S P i j k) :
    Function.Injective h.cut.cutPt ∧ h.cut.d0 ≠ h.cut.d1 ∧
      (∀ p, h.cut.OnCut p ∨ h.cut.StrictLeft p ∨ h.cut.StrictRight p) ∧
      (∀ p, ¬(h.cut.StrictLeft p ∧ h.cut.StrictRight p)) ∧
      (∀ c c', h.cut.sideParity c = h.cut.sideParity c' ↔ h.cut.DualReach c c') ∧
      (∃ c, h.cut.LeftCell c) ∧ (∃ c, h.cut.RightCell c) := by
  have hmix : h.cut.d0 ≠ h.cut.d1 := by
    show AxisSign.negative ≠ AxisSign.positive
    decide
  obtain ⟨h10, hl, hr⟩ := h.cut.g1_10 hmix
  have hz : ∀ a b : ZMod 2, a = b ∨ a = b + 1 := by decide
  have hz' : ∀ a : ZMod 2, a ≠ a + 1 := by decide
  refine ⟨h.cut.cutPt_injective, hmix, ?_, ?_, h10, hl, hr⟩
  · intro p
    by_cases hon : h.cut.OnCut p
    · exact Or.inl hon
    · rcases hz (h.cut.pointParity p) h.cut.leftValue with e | e
      · exact Or.inr (Or.inl ⟨hon, e⟩)
      · exact Or.inr (Or.inr ⟨hon, e⟩)
  · rintro p ⟨h1, h2⟩
    exact hz' _ (h1.2.symm.trans h2.2)

end Claim32

section Shielded

variable {S : System 2 Label} {P : TypedPath 2 S.glue.interactionLaw}

/-- **Rows 19 / 32, common core** (mrw. 819–852, repaired S02/X1).  Let `a ≤ b`, glue `a`
point east and be visible from the south, glue `b` be visible from the north (against
`O(P,σ)`), and let `P` be producible.  For the glue cut from glue `a` (south tail) to glue `b`
(north tail), every seed tile and every tile `P_n`, `n ≤ a`, is strictly left.

Proof: the micro point just before the midpoint of glue `a` is strictly left (it is incident to
the left cell of the first core step); from there the micro walk back to `P_0`, the anchor
segment to the parent seed tile and the seed–seed segments of a connecting chain (the seed is
an assembly) are walks along segments of `O(P,σ)`.  None of their points is a core point
(simplicity of `P`, vacancy of the seed at the tiles of `P`, and the parent is not `P_1`), and
none is on a tail (the visibility of glues `a` and `b` is against `O(P,σ)`), so the side parity
is constant along them (G1.6). -/
theorem glueCut_strictLeft {a b : ℕ} (hab : a ≤ b)
    (hb : b + 1 < (positionPath P).vertices.length) (hP : ProduciblePath S P)
    (hva : GlueVisible S P a south) (hea : GluePoints P a east)
    (hvb : GlueVisible S P b north) (hnd : a = b → AxisSign.negative ≠ AxisSign.positive) :
    (∀ x ∈ S.seed.support,
      (glueCut (positionPath P) hab hb .negative .positive hva.lattice hvb.lattice hnd).StrictLeft
        (scale4Position x)) ∧
    ∀ n ≤ a,
      (glueCut (positionPath P) hab hb .negative .positive hva.lattice hvb.lattice hnd).StrictLeft
        (scale4Position (pathPos P n)) := by
  obtain ⟨parent, hanch⟩ := hP
  have hlenP : (positionPath P).vertices.length = P.nodes.length := positionPath_length P
  have VP : ∀ n, n < P.nodes.length → (positionPath P).vertexAt n = pathPos P n :=
    fun n hn => positionPath_vertexAt P hn
  set L := positionPath P with hL
  set κ := glueCut L hab hb .negative .positive hva.lattice hvb.lattice hnd with hκ
  set W := microWalk L with hW
  obtain ⟨M, hM⟩ : ∃ M, L.vertices.length = M + 1 := ⟨L.vertices.length - 1, by omega⟩
  have hWlen : MicroPath.len W = 4 * M := by
    unfold MicroPath.len; rw [hW, microWalk_length]; omega
  have Winj : ∀ t t', t ≤ 4 * M → t' ≤ 4 * M → W.pt t = W.pt t' → t = t' :=
    fun t t' ht ht' h => (e4_micro L).2.2.2 t t' (by omega) (by omega) h
  -- the seed is vacant at every tile of `P`
  have vac : ∀ n, n < P.nodes.length → pathPos P n ∉ S.seed.support := by
    intro n hn hs
    have hmem : pathNode P n ∈ P.nodes := by
      rw [pathNode_eq_getElem P hn]; exact List.getElem_mem hn
    exact hs (hanch.vacant _ hmem)
  have hpar : parent.1 ∈ S.seed.support := by
    have h1 : S.seed parent.1 = some parent.2 := hanch.parent_occupied
    show S.seed parent.1 ≠ none
    rw [h1]; exact Option.some_ne_none _
  have hadjPar : Adjacent (pathPos P 0) parent.1 := by
    obtain ⟨dir, hdir, -⟩ := hanch.parent_step
    rw [pathPos_zero]; exact ⟨dir, hdir.symm⟩
  -- points on a segment of `O(P,σ)` that are not core points are off the cut
  have offO : ∀ x, (∃ s ∈ obstacles S P, SegmentHits s x) →
      (∀ t, 4 * a + 2 ≤ t → t ≤ 4 * b + 2 → W.pt t ≠ x) → ¬κ.OnCut x := by
    rintro x ⟨s, hs, hhit⟩ hcore hon
    rcases glueCut_onCut hon with ⟨t, h1, h2, he⟩ | hr | hr
    · exact hcore t h1 h2 he
    · rw [VP a (by omega), VP (a + 1) (by omega)] at hr
      exact hva.2 s hs x hr hhit
    · rw [VP b (by omega), VP (b + 1) (by omega)] at hr
      exact hvb.2 s hs x hr hhit
  have Wbond : ∀ t ≤ 4 * M, ∃ s ∈ obstacles S P, SegmentHits s (W.pt t) := by
    intro t ht
    obtain ⟨s, hs, hh⟩ := microWalk_hits L (by omega) (t := t) (by omega)
    exact ⟨s, pathObstacles_subset S P hs, hh⟩
  have offW : ∀ t ≤ 4 * a + 1, ¬κ.OnCut (W.pt t) := by
    intro t ht
    refine offO _ (Wbond t (by omega)) ?_
    intro t' h1 h2 he
    have := Winj t' t (by omega) (by omega) he
    omega
  have coreBond : ∀ t, 4 * a + 2 ≤ t → t ≤ 4 * b + 2 → ∃ c l, c + 1 ≤ M ∧ 1 ≤ l ∧ l ≤ 4 ∧
      W.pt t = segPt (pathPos P c) (pathPos P (c + 1)) l := by
    intro t h1 h2
    obtain ⟨c, l, hc, hl1, hl4, -, hpt⟩ := microWalk_pt_bond L (t := t) (by omega) (by omega)
    rw [VP c (by omega), VP (c + 1) (by omega)] at hpt
    exact ⟨c, l, by omega, hl1, hl4, hpt⟩
  -- seed–seed segments are off the cut
  have seedSegOff : ∀ s s', s ∈ S.seed.support → s' ∈ S.seed.support → Adjacent s s' →
      ∀ k ≤ 4, ¬κ.OnCut (segPt s s' k) := by
    intro s s' hs hs' hadj k hk
    refine offO _ ⟨(s, s'), Or.inl (Or.inr ⟨hadj, hs, hs'⟩),
      (segmentHits_iff hadj _).mpr ⟨k, hk, rfl⟩⟩ ?_
    intro t h1 h2 he
    obtain ⟨c, l, hc, hl1, hl4, hpt⟩ := coreBond t h1 h2
    rw [hpt] at he
    rcases segPt_share (pathPos_adjacent P (by omega)) hadj hl4 hk he with e | e | e | e
    · exact vac c (by omega) (by rw [e]; exact hs)
    · exact vac c (by omega) (by rw [e]; exact hs')
    · exact vac (c + 1) (by omega) (by rw [e]; exact hs)
    · exact vac (c + 1) (by omega) (by rw [e]; exact hs')
  -- the anchor segment is off the cut
  have hP1 : pathPos P 1 ≠ parent.1 := fun e => vac 1 (by omega) (by rw [e]; exact hpar)
  have anchorOff : ∀ k ≤ 4, ¬κ.OnCut (segPt (pathPos P 0) parent.1 k) := by
    intro k hk
    refine offO _ ⟨(pathPos P 0, parent.1), Or.inr ⟨pathPos_zero P, hadjPar, hpar⟩,
      (segmentHits_iff hadjPar _).mpr ⟨k, hk, rfl⟩⟩ ?_
    intro t h1 h2 he
    obtain ⟨c, l, hc, hl1, hl4, hpt⟩ := coreBond t h1 h2
    rw [hpt] at he
    rcases segPt_share (pathPos_adjacent P (by omega)) hadjPar hl4 hk he with e | e | e | e
    · have hc0 : c = 0 := pathPos_inj P (by omega) (by omega) e
      subst hc0
      have := segPt_fan (pathPos_adjacent P (a := 0) (by omega)) hadjPar hP1 hl4 hk he
      omega
    · exact vac c (by omega) (by rw [e]; exact hpar)
    · have := pathPos_inj P (by omega) (by omega) e; omega
    · exact vac (c + 1) (by omega) (by rw [e]; exact hpar)
  -- the germ: the micro point before the midpoint of glue `a` is strictly left
  obtain ⟨-, hx1, hy1⟩ := (gluePoints_east_iff P a).mp hea
  have hgerm : κ.StrictLeft (W.pt (4 * a + 1)) := by
    refine ⟨offW _ le_rfl, ?_⟩
    have hp : W.pt (4 * a + 1) = (4 * pathPos P a 0 + 1, 4 * pathPos P a 1) := by
      rw [hW, microWalk_glue L (c := a) (by omega) (k := 1) (by norm_num), VP a (by omega),
        VP (a + 1) (by omega)]
      simp only [segPt, hx1, hy1, Nat.cast_one, one_mul, Prod.mk.injEq]
      constructor <;> ring
    have hstart : κ.core.pt 0 = scale4Midpoint (L.vertexAt a) (L.vertexAt (a + 1)) :=
      glueCut_start
    rw [VP a (by omega), VP (a + 1) (by omega)] at hstart
    have hc0 : κ.cutPt 0 = (4 * pathPos P a 0 + 2, 4 * pathPos P a 1) := by
      have e2 := κ.cutPt_nat (x := 0) (by omega)
      simp only [Nat.cast_zero] at e2
      rw [e2, hstart]
      simp only [scale4Midpoint, hx1, hy1, Prod.mk.injEq]
      constructor <;> ring
    have hcm1 : κ.cutPt (-1) = (4 * pathPos P a 0 + 2, 4 * pathPos P a 1 - 1) := by
      have e1 := κ.cutPt_ray0' 1
      have hd : κ.d0.coefficient = -1 := rfl
      rw [hd] at e1
      simp only [Nat.cast_one, mul_one] at e1
      rw [e1]
      unfold TwoEndedCut.X0 TwoEndedCut.y0
      rw [hstart]
      simp only [scale4Midpoint, hx1, hy1, Prod.mk.injEq]
      constructor <;> ring
    have hcell : leftCell (κ.cutPt (-1)) (κ.cutPt 0) =
        (4 * pathPos P a 0 + 1, 4 * pathPos P a 1 - 1) := by
      rw [hcm1, hc0]
      unfold leftCell
      rw [if_neg (by dsimp only; omega), if_neg (by dsimp only; omega),
        if_pos (by dsimp only; constructor <;> omega)]
      refine Prod.ext ?_ ?_ <;> dsimp only <;> omega
    have hinc : CellIncident (W.pt (4 * a + 1)) (4 * pathPos P a 0 + 1, 4 * pathPos P a 1 - 1) := by
      rw [hp]; unfold CellIncident; dsimp only; omega
    rw [κ.leftValue_eq, hcell, κ.g1_5.2.1 _ (offW _ le_rfl) _ hinc]
  -- the tiles `P_n`, `n ≤ a`
  have tileW : ∀ n, n ≤ a → W.pt (4 * n) = scale4Position (pathPos P n) := by
    intro n hn
    have := microWalk_glue L (c := n) (by omega) (k := 0) (by norm_num)
    rw [add_zero, segPt_zero, VP n (by omega)] at this
    exact this
  have walkLeft : ∀ n ≤ a, κ.StrictLeft (W.pt (4 * n)) := by
    intro n hn
    have hw := κ.pointParity_walk (fun i => W.pt (4 * n + i)) (4 * a + 1 - 4 * n)
      (fun i hi => W.pt_unitStep (by rw [hWlen]; omega))
      (fun i hi => offW _ (by omega)) _ le_rfl
    simp only [add_zero] at hw
    rw [show 4 * n + (4 * a + 1 - 4 * n) = 4 * a + 1 by omega] at hw
    exact ⟨offW _ (by omega), by rw [← hw]; exact hgerm.2⟩
  -- the parent seed tile
  have parLeft : κ.StrictLeft (scale4Position parent.1) := by
    have hw := κ.pointParity_walk (fun k => segPt (pathPos P 0) parent.1 k) 4
      (fun k _ => segPt_unitStep hadjPar k) (fun k hk => anchorOff k hk) _ le_rfl
    simp only [segPt_zero, segPt_four] at hw
    have h0 := walkLeft 0 (Nat.zero_le _)
    rw [tileW 0 (Nat.zero_le _)] at h0
    have hoff := anchorOff 4 le_rfl
    rw [segPt_four] at hoff
    exact ⟨hoff, by rw [hw]; exact h0.2⟩
  -- every seed tile, along a chain of seed–seed segments
  have seedLeft : ∀ x, Relation.ReflTransGen (RestrictedEdge Adjacent S.seed.support) parent.1 x →
      κ.StrictLeft (scale4Position x) := by
    intro x hr
    induction hr with
    | refl => exact parLeft
    | tail _ hbc ih =>
      obtain ⟨hb1, hc1, hadj⟩ := hbc
      have hw := κ.pointParity_walk (fun k => segPt _ _ k) 4
        (fun k _ => segPt_unitStep hadj k) (fun k hk => seedSegOff _ _ hb1 hc1 hadj k hk) _ le_rfl
      simp only [segPt_zero, segPt_four] at hw
      have hoff := seedSegOff _ _ hb1 hc1 hadj 4 le_rfl
      rw [segPt_four] at hoff
      exact ⟨hoff, by rw [hw]; exact ih.2⟩
  refine ⟨fun x hx => seedLeft x (S.seed_isAssembly.connected hpar hx), fun n hn => ?_⟩
  rw [← tileW n hn]
  exact walkLeft n hn

variable {i j k : ℕ}

/-- **Row 19 — Claim 3.3** (mrw. 817–852, repaired S02/X1).  For a shield `(i, j, k)` of a
producible path, every seed tile and every tile of `P_{0..i}` is strictly left of the cut `c`;
hence `dom(σ ∪ asm(P_{0..i}))` misses the workspace `C` (`claim33_not_workspace`). -/
theorem IsShield.claim33 (h : IsShield S P i j k) (hP : ProduciblePath S P) :
    (∀ x ∈ S.seed.support, h.cut.StrictLeft (scale4Position x)) ∧
      ∀ n ≤ i, h.cut.StrictLeft (scale4Position (pathPos P n)) :=
  glueCut_strictLeft h.lt_ik.le h.len_pos hP h.vis_i h.east_i h.vis_k _

end Shielded

section Claim34

variable {S : System 2 Label} {P : TypedPath 2 S.glue.interactionLaw} {i j k : ℕ}

end Claim34

section RegionD

variable {S : System 2 Label} {P : TypedPath 2 S.glue.interactionLaw} {i j k : ℕ}

/-- **Row 32 — Claim 3.12** (mrw. 1325–1328, the analogue of Claim 3.3 with `j`, `d`, `D`).
Every seed tile and every tile of `P_{0..j}` is strictly left of `d`. -/
theorem IsShield.claim312 (h : IsShield S P i j k) (hP : ProduciblePath S P) :
    (∀ x ∈ S.seed.support, h.cutD.StrictLeft (scale4Position x)) ∧
      ∀ n ≤ j, h.cutD.StrictLeft (scale4Position (pathPos P n)) :=
  glueCut_strictLeft h.le_jk h.len_pos hP h.vis_j h.east_j h.vis_k _

end RegionD

end MRW20

end Tile



end

-- source: Tile.MRW20.Route.ContactCut
section

namespace Tile

namespace MRW20

namespace Route

open Geometry Geometry.Planar ATAM ATAM.Paths

variable {Label : Type*} [DecidableEq Label]

section Micro

variable (L : LatticePath 2)

/-- A micro step `t → t + 1` of the micro walk is micro step `t % 4` of bond `t / 4`. -/
theorem mw_step_seg {t : ℕ} (ht : t < 4 * (L.vertices.length - 1)) :
    MicroPath.pt (microWalk L) t = segPt (L.vertexAt (t / 4)) (L.vertexAt (t / 4 + 1)) (t % 4) ∧
      MicroPath.pt (microWalk L) (t + 1) =
        segPt (L.vertexAt (t / 4)) (L.vertexAt (t / 4 + 1)) (t % 4 + 1) := by
  have e1 := microWalk_glue L (c := t / 4) (by omega) (k := t % 4) (by omega)
  have e2 := microWalk_glue L (c := t / 4) (by omega) (k := t % 4 + 1) (by omega)
  rw [show 4 * (t / 4) + t % 4 = t by omega] at e1
  rw [show 4 * (t / 4) + (t % 4 + 1) = t + 1 by omega] at e2
  exact ⟨e1, e2⟩

end Micro

section Bonds

end Bonds

section CutFacts

variable {law : Model.InteractionLaw (GluePort Label)}

variable {S : System 2 Label} {P : TypedPath 2 S.glue.interactionLaw} {i j k : ℕ}

theorem cut_cutPt_nat (h : IsShield S P i j k) {u : ℕ} (hu : u ≤ 4 * (k - i)) :
    h.cut.cutPt (u : ℤ) = Ppt P (4 * i + 2 + u) := by
  rw [TwoEndedCut.cutPt_nat (κ := h.cut) (x := u) (by rw [cut_m h]; exact hu), cut_core_pt h hu]

end CutFacts

section Walk

variable {law : Model.InteractionLaw (GluePort Label)}

variable {S : System 2 Label} {P : TypedPath 2 S.glue.interactionLaw} {i j k : ℕ}

variable {h : IsShield S P i j k} {W : LatticePath 2}

end Walk

section Aux

variable {law : Model.InteractionLaw (GluePort Label)}

variable {S : System 2 Label} {P : TypedPath 2 S.glue.interactionLaw} {i j k : ℕ}
  {h : IsShield S P i j k} {W : LatticePath 2} {a b d e : ℕ}

section Basic

variable (hW : ContactWalk h W) (hI : Inversion P i k W a b d e)

include hW hI

theorem m1_ge : 6 ≤ auxM1 i e := by
  have := inv_two_le hW hI; unfold auxM1; omega

end Basic

section Cross

variable (hW : ContactWalk h W) (hI : Inversion P i k W a b d e)

include hW hI

end Cross

section Build

variable (hW : ContactWalk h W) (hI : Inversion P i k W a b d e)

include hW hI

theorem auxCut_m : (auxCut hW hI).m = auxM2 i e b W + 2 :=
  ofPoints_len (auxF P i k e b W) (auxM2 i e b W + 2) (fun _ hu => auxF_step hW hI hu) (fun _ _ hu hu' hc => auxF_inj hW hI hu hu' hc)

theorem auxCut_pt {u : ℕ} (hu : u ≤ auxM2 i e b W + 2) :
    (auxCut hW hI).core.pt u = auxF P i k e b W u :=
  ofPoints_pt (auxF P i k e b W) (auxM2 i e b W + 2) (fun _ hu => auxF_step hW hI hu) (fun _ _ hu hu' hc => auxF_inj hW hI hu hu' hc) hu

theorem auxCut_cutPt_nat {u : ℕ} (hu : u ≤ auxM2 i e b W + 2) :
    (auxCut hW hI).cutPt (u : ℤ) = auxF P i k e b W u := by
  rw [TwoEndedCut.cutPt_nat (κ := auxCut hW hI) (x := u) (by rw [auxCut_m]; exact hu),
    auxCut_pt hW hI hu]

/-- On the common arc (`l^i`, `J`, `E[P_{i+1..e}]`) `s` and `c` have the same points. -/
theorem auxCut_low {K : ℤ} (hK : K ≤ auxM1 i e) : (auxCut hW hI).cutPt K = h.cut.cutPt K := by
  have hm1 := m1_le hW hI
  have hle := m12 hW hI (b := b)
  by_cases h0 : K ≤ 0
  · rw [TwoEndedCut.cutPt_ray0 (auxCut hW hI) h0, TwoEndedCut.cutPt_ray0 h.cut h0]
    have e0 : (auxCut hW hI).core.pt 0 = h.cut.core.pt 0 := by
      rw [auxCut_pt hW hI (Nat.zero_le _), auxF_zero hW hI]
    simp only [TwoEndedCut.X0, TwoEndedCut.y0, e0, cut_d0_coeff h, auxCut_d0_coeff hW hI]
  · obtain ⟨n, rfl⟩ : ∃ n : ℕ, K = n := ⟨K.toNat, by omega⟩
    rw [auxCut_cutPt_nat hW hI (u := n) (by omega), auxF_A hW hI (u := n) (by omega),
      cut_cutPt_nat h (u := n) (by omega)]

theorem auxCut_X1 : (auxCut hW hI).X1 = (glueMid P k).1 := by
  show ((auxCut hW hI).core.pt (auxCut hW hI).m).1 = _
  rw [auxCut_m, auxCut_pt hW hI le_rfl, auxF_T hW hI (u := auxM2 i e b W + 2) (by omega),
    show auxM2 i e b W + 2 - auxM2 i e b W = 2 by omega, segPt_tstar_two hW]

theorem auxCut_y1 : (auxCut hW hI).y1 = 4 * lastV W 1 := by
  show ((auxCut hW hI).core.pt (auxCut hW hI).m).2 = _
  rw [auxCut_m, auxCut_pt hW hI le_rfl, auxF_T hW hI (u := auxM2 i e b W + 2) (by omega),
    show auxM2 i e b W + 2 - auxM2 i e b W = 2 by omega, segPt_tstar_two hW]

theorem auxCut_X0 : (auxCut hW hI).X0 = h.cut.X0 := by
  show ((auxCut hW hI).core.pt 0).1 = (h.cut.core.pt 0).1
  rw [auxCut_pt hW hI (Nat.zero_le _), auxF_zero hW hI]

/-- The north tail of `s` runs along the north tail of `c`. -/
theorem auxCut_high {K : ℤ} (hK : ((auxM2 i e b W + 2 : ℕ) : ℤ) ≤ K) :
    (auxCut hW hI).cutPt K = h.cut.cutPt
      (h.cut.m + (4 * lastV W 1 - (glueMid P k).2) + (K - (auxM2 i e b W + 2 : ℕ))) := by
  have hY := hW.term_y
  rw [TwoEndedCut.cutPt_ray1 (auxCut hW hI) (k := K) (by rw [auxCut_m]; exact hK),
    cut_high h (by omega), auxCut_X1 hW hI, auxCut_y1 hW hI, cut_X1 h, cut_y1 h, auxCut_m,
    auxCut_d1_coeff hW hI]
  exact pt_eq rfl (by ring)

theorem auxCut_inClosedRight : h.cut.CurveInClosedRight (auxCut hW hI) := by
  have hm1 := m1_le hW hI
  have hm1' := m1_ge hW hI
  have hm2 : auxM2 i e b W = auxM1 i e + 4 * (W.vertices.length - 1 - b) := rfl
  have hb := hI.lt_b
  rintro E ⟨K, hK⟩
  by_cases r1 : K + 1 ≤ auxM1 i e
  · rw [auxCut_low hW hI (K := K) (by omega), auxCut_low hW hI (K := K + 1) r1] at hK
    exact Or.inl ⟨K, hK⟩
  by_cases r2 : K + 1 ≤ auxM2 i e b W
  · obtain ⟨n, rfl⟩ : ∃ n : ℕ, K = n := ⟨K.toNat, by omega⟩
    rw [show (n : ℤ) + 1 = ((n + 1 : ℕ) : ℤ) by push_cast; ring,
      auxCut_cutPt_nat hW hI (u := n) (by omega), auxCut_cutPt_nat hW hI (u := n + 1) (by omega),
      auxF_B hW hI (u := n) (by omega) (by omega), auxF_B hW hI (u := n + 1) (by omega) (by omega),
      show 4 * b + (n + 1 - auxM1 i e) = 4 * b + (n - auxM1 i e) + 1 by omega] at hK
    obtain ⟨e1, e2⟩ := mw_step_seg W (t := 4 * b + (n - auxM1 i e)) (by omega)
    unfold Wpt at hK
    rw [e1, e2] at hK
    exact hW.bond_right _ (by omega) _ (Nat.mod_lt _ (by norm_num)) E hK
  by_cases r3 : K + 1 ≤ auxM2 i e b W + 2
  · obtain ⟨n, rfl⟩ : ∃ n : ℕ, K = n := ⟨K.toNat, by omega⟩
    rw [show (n : ℤ) + 1 = ((n + 1 : ℕ) : ℤ) by push_cast; ring,
      auxCut_cutPt_nat hW hI (u := n) (by omega), auxCut_cutPt_nat hW hI (u := n + 1) (by omega),
      auxF_T hW hI (u := n) (by omega), auxF_T hW hI (u := n + 1) (by omega),
      show n + 1 - auxM2 i e b W = n - auxM2 i e b W + 1 by omega] at hK
    exact hW.term_right _ (by omega) E hK
  · rw [auxCut_high hW hI (K := K) (by omega), auxCut_high hW hI (K := K + 1) (by omega),
      show h.cut.m + (4 * lastV W 1 - (glueMid P k).2) + (K + 1 - (auxM2 i e b W + 2 : ℕ)) =
        h.cut.m + (4 * lastV W 1 - (glueMid P k).2) + (K - (auxM2 i e b W + 2 : ℕ)) + 1 by
        ring] at hK
    exact Or.inl ⟨_, hK⟩

end Build

section Final

/-- Some column lies strictly west of the first `n + 1` values of `F`. -/
theorem exists_west (F : ℕ → Point) : ∀ n : ℕ, ∃ x : ℤ, ∀ t ≤ n, x < (F t).1
  | 0 => ⟨(F 0).1 - 1, fun t ht => by rw [Nat.le_zero.mp ht]; omega⟩
  | n + 1 => by
    obtain ⟨x, hx⟩ := exists_west F n
    refine ⟨min x ((F (n + 1)).1 - 1), fun t ht => ?_⟩
    rcases Nat.lt_or_ge t (n + 1) with h | h
    · have := hx t (by omega); omega
    · obtain rfl : t = n + 1 := by omega
      omega

variable (hW : ContactWalk h W) (hI : Inversion P i k W a b d e)

include hW hI

/-- **P3 §5 (5.3)**: `4·P_d` (on `c`, off `s`) is strictly left of `s` (G1.11 with the
far-west cell, G1.7). -/
theorem Pd_strictLeft : (auxCut hW hI).StrictLeft (scale4Position (pathPos P d)) := by
  have hm1 := m1_eq hW hI
  have hm1' := m1_le hW hI
  have hm2 : auxM2 i e b W = auxM1 i e + 4 * (W.vertices.length - 1 - b) := rfl
  have hb := hI.lt_b
  have hab := hI.lt_ab
  have hed := hI.lt_ed
  have hdk := hI.le_dk
  have hle := hI.le_e
  have hlen := h.lt_len
  -- the far-west cell, left for both cuts (G1.7)
  obtain ⟨x1, hx1⟩ := exists_west (MicroPath.pt h.cut.core) h.cut.m
  obtain ⟨x2, hx2⟩ := exists_west (MicroPath.pt (auxCut hW hI).core) (auxCut hW hI).m
  have hwk : h.cut.LeftCell (min x1 x2, 0) :=
    ((h.cut.g1_7).2.2.2.2.2.2.2 ⟨rfl, rfl⟩).1 _ fun t ht =>
      lt_of_le_of_lt (min_le_left _ _) (hx1 t ht)
  have hws : (auxCut hW hI).LeftCell (min x1 x2, 0) :=
    (((auxCut hW hI).g1_7).2.2.2.2.2.2.2 ⟨rfl, rfl⟩).1 _ fun t ht =>
      lt_of_le_of_lt (min_le_right _ _) (hx2 t ht)
  have nest := h.cut.g1_11 (auxCut hW hI)
    (fun hc => by rw [cut_d0 h, cut_d1 h] at hc; cases hc)
    (fun hc => by change AxisSign.negative = AxisSign.positive at hc; cases hc)
    (auxCut_inClosedRight hW hI) _ hwk hws
  apply nest.2.2.2.2
  · -- `4·P_d` is on `c`
    have := h.onCut_segPt (n := d) (t := 0) (by omega) hdk (by norm_num)
      (fun hd => by omega) (fun _ => by norm_num)
    rwa [segPt_zero] at this
  · -- `4·P_d` is not on `s`
    intro hon
    rcases ((auxCut hW hI).onCut_iff _).mp hon with ⟨u, hu, hpu⟩ | ⟨n, -, hn⟩ | ⟨n, -, hn⟩
    · rw [auxCut_m] at hu
      rw [auxCut_pt hW hI hu] at hpu
      rcases (show u ≤ auxM1 i e ∨ (auxM1 i e ≤ u ∧ u ≤ auxM2 i e b W) ∨ auxM2 i e b W ≤ u by
        omega) with r | r | r
      · rw [auxF_A hW hI r, ← Ppt_vertex P (n := d) (by omega)] at hpu
        have := Ppt_inj P (by omega) (by omega) hpu
        omega
      · rw [auxF_B hW hI r.1 r.2, ← hI.at_a] at hpu
        unfold Wpt at hpu
        rw [← mw_vertex W (n := a) (by omega)] at hpu
        have := mw_inj W (by omega) (by omega) hpu
        omega
      · rw [auxF_T hW hI r, segPt_tstar] at hpu
        simp only [scale4Position, Prod.mk.injEq] at hpu
        have hu0 : u - auxM2 i e b W = 0 := by
          rcases tδ_cases hW with ⟨hd, -⟩ | ⟨hd, -⟩ <;> rw [hd] at hpu <;> omega
        rw [hu0] at hpu
        simp only [Nat.cast_zero, zero_mul, add_zero] at hpu
        have heq : lastV W = W.vertexAt a := by
          rw [hI.at_a]; exact position2_ext (by omega) (by omega)
        have := W.vertexAt_inj (by omega) (by omega) heq
        omega
    · have h1 := congrArg Prod.fst hn
      simp only [TwoEndedCut.ray0Pt, scale4Position] at h1
      rw [auxCut_X0 hW hI, cut_X0 h] at h1
      omega
    · have h1 := congrArg Prod.fst hn
      simp only [TwoEndedCut.ray1Pt, scale4Position] at h1
      rw [auxCut_X1 hW hI] at h1
      rcases tδ_cases hW with ⟨-, hX⟩ | ⟨-, hX⟩ <;> omega

/-- **Row 29 core (P3 §6).**  An inversion with minimal `e` is impossible. -/
theorem inversion_false : False := by
  have hm1 := m1_eq hW hI
  have hm1' := m1_le hW hI
  have hm1g := m1_ge hW hI
  have hm2 : auxM2 i e b W = auxM1 i e + 4 * (W.vertices.length - 1 - b) := rfl
  have hb := hI.lt_b
  have hab := hI.lt_ab
  have hlen := h.lt_len
  have h2 := inv_len hW hI
  have hY := hW.term_y
  -- the micro walk of `W_{0..a}` runs from `4·P_{i+1}` (on `s`) to `4·P_d` (strictly left)
  have hstep : ∀ t < 4 * a, UnitStep (Wpt W t) (Wpt W (t + 1)) := fun t ht => mw_step W (by omega)
  have hβ0 : (auxCut hW hI).OnCut (Wpt W 0) := by
    refine ⟨((2 : ℕ) : ℤ), ?_⟩
    rw [auxCut_cutPt_nat hW hI (u := 2) (by omega), auxF_A hW hI (u := 2) (by omega)]
    have e0 := mw_vertex W (n := 0) (by omega)
    rw [Nat.mul_zero] at e0
    unfold Wpt
    rw [e0, show 4 * i + 2 + 2 = 4 * (i + 1) by ring, Ppt_vertex P (n := i + 1) (by omega),
      hW.head]
  have hβa : (auxCut hW hI).StrictLeft (Wpt W (4 * a)) := by
    unfold Wpt
    rw [mw_vertex W (n := a) (by omega), hI.at_a]
    exact Pd_strictLeft hW hI
  obtain ⟨τ, hτ, hτon, -, hafter, hnotcut⟩ := (auxCut hW hI).g1_14 (Wpt W) (4 * a) hstep hβ0 hβa
  -- the departing step is a route step: a `RightEdge` of `c`
  obtain ⟨E, hE⟩ := UnitEdge.exists_traverses (hstep τ hτ)
  obtain ⟨e1, e2⟩ := mw_step_seg W (t := τ) (by omega)
  have hER : h.cut.RightEdge E := by
    have hE' : E.Traverses (segPt (W.vertexAt (τ / 4)) (W.vertexAt (τ / 4 + 1)) (τ % 4))
        (segPt (W.vertexAt (τ / 4)) (W.vertexAt (τ / 4 + 1)) (τ % 4 + 1)) := by
      unfold Wpt at hE; rw [e1, e2] at hE; exact hE
    exact hW.bond_right _ (by omega) _ (Nat.mod_lt _ (by norm_num)) E hE'
  have hEs : ¬(auxCut hW hI).isCutEdge E := hnotcut E hE
  -- its flanks are `s`-left
  have hq := hafter (τ + 1) (by omega) (by omega)
  have hfl := (auxCut hW hI).flank_parity_of_offcut hE hq.1
  have hsLo : (auxCut hW hI).LeftCell E.flankLo := by
    unfold TwoEndedCut.LeftCell; rw [hfl.1]; exact hq.2
  -- where is the last contact `x = W(τ)` on `s`?
  obtain ⟨K, hK⟩ := hτon
  by_cases r1 : K + 1 ≤ auxM1 i e
  · -- common arc of `c` and `s` (G1.12): the departing step would have `c`-left flanks
    have l0 := auxCut_low hW hI (K := K - 1) (by omega)
    have l1 := auxCut_low hW hI (K := K) (by omega)
    have l2 := auxCut_low hW hI (K := K + 1) r1
    have st1 : (auxCut hW hI).IsCutStep ((auxCut hW hI).cutPt (K - 1)) ((auxCut hW hI).cutPt K) :=
      ⟨K - 1, rfl, by rw [sub_add_cancel]⟩
    have st2 : (auxCut hW hI).IsCutStep ((auxCut hW hI).cutPt K) ((auxCut hW hI).cutPt (K + 1)) :=
      ⟨K, rfl, rfl⟩
    have ct1 : h.cut.IsCutStep ((auxCut hW hI).cutPt (K - 1)) ((auxCut hW hI).cutPt K) := by
      rw [l0, l1]; exact ⟨K - 1, rfl, by rw [sub_add_cancel]⟩
    have ct2 : h.cut.IsCutStep ((auxCut hW hI).cutPt K) ((auxCut hW hI).cutPt (K + 1)) := by
      rw [l1, l2]; exact ⟨K, rfl, rfl⟩
    have hEx : E.base = (auxCut hW hI).cutPt K ∨ E.tip = (auxCut hW hI).cutPt K := by
      rw [hK]
      rcases hE with ⟨h1, -⟩ | ⟨h1, -⟩
      · exact Or.inl h1.symm
      · exact Or.inr h1.symm
    have hEc : ¬h.cut.isCutEdge E := by
      intro hc
      have hEx' := hEx
      rw [l1] at hEx'
      rcases h.cut.cutEdge_at hEx' hc with ht | ht
      · rw [← l0, ← l1] at ht
        exact hEs ⟨K - 1, by rw [sub_add_cancel]; exact ht⟩
      · rw [← l1, ← l2] at ht
        exact hEs ⟨K, ht⟩
    have g12 := (h.cut.g1_12 (auxCut hW hI) ct1 ct2 st1 st2).2.2 E hEx hEc hEs
    have hcLo : h.cut.LeftCell E.flankLo := g12.1.1.mpr hsLo
    rcases hER with hc | ⟨hr, -⟩
    · exact hEc hc
    · exact TwoEndedCut.zmod2_not_self_add_one _ (hcLo.symm.trans hr)
  · by_cases r2 : K ≤ auxM2 i e b W
    · -- `x ∈ E[W_{b..N}]`: excluded by simplicity of `W`
      obtain ⟨n, rfl⟩ : ∃ n : ℕ, K = n := ⟨K.toNat, by omega⟩
      rw [auxCut_cutPt_nat hW hI (u := n) (by omega), auxF_B hW hI (u := n) (by omega) (by omega)]
        at hK
      unfold Wpt at hK
      have := mw_inj W (by omega) (by omega) hK
      omega
    · by_cases r3 : K ≤ auxM2 i e b W + 2
      · -- `x` in the open terminal half segment: its bond would contain `W_N`
        obtain ⟨n, rfl⟩ : ∃ n : ℕ, K = n := ⟨K.toNat, by omega⟩
        rw [auxCut_cutPt_nat hW hI (u := n) (by omega), auxF_T hW hI (u := n) (by omega)] at hK
        unfold Wpt at hK
        rw [e1] at hK
        rcases seg_meet (by omega : n - auxM2 i e b W < 4) (Nat.mod_lt τ (by norm_num))
            (fun _ => adj_tstar hW) (fun _ => W.adjacent_vertexAt (by omega)) hK with
          ⟨h0, -, -⟩ | ⟨-, -, ht, -⟩
        · omega
        · rcases ht with ht | ht
          · have := W.vertexAt_inj (by omega) (by omega) ht
            omega
          · have := W.vertexAt_inj (by omega) (by omega) ht
            omega
      · -- `x` on the north tail of `s`, i.e. on the open north tail of `c`
        rw [auxCut_high hW hI (K := K) (by omega)] at hK
        obtain ⟨g, σ, hg, hσ, -, eg⟩ := mw_bond W h2 (t := τ) (by omega)
        unfold Wpt at hK
        rw [eg] at hK
        apply (bond_avoids_rays h (W.adjacent_vertexAt hg) (hW.bond_right g hg) hσ).2
        rw [← hK, cut_high h (by omega)]
        exact (onRay1_iff h _).mpr ⟨rfl, by show h.cut.y1 < h.cut.y1 + _; omega⟩

end Final

end Aux

end Route

end MRW20

end Tile



end

-- source: Tile.MRW20.Dominant
section

namespace Tile

namespace MRW20

open Geometry Geometry.Planar ATAM ATAM.Paths

variable {Label : Type*} [DecidableEq Label]

section Defs

variable {law : Model.InteractionLaw (GluePort Label)}

end Defs

section Rows

variable {S : System 2 Label} {P : TypedPath 2 S.glue.interactionLaw} {i j k m : ℕ}

/-- **Row 21 — existence of the dominant index** (mrw. 909–918, S18).  The eligible set is
nonempty: `P_{i+1}` if `v_y ≥ 0`, `P_j` if `v_y < 0` (`i < j ≤ k`); take a minimum of `H₄`,
then the easternmost tile among the minimizers. -/
theorem IsShield.exists_dominant (h : IsShield S P i j k) : ∃ m, IsDominant P i j k m := by
  classical
  have hv := h.vector_east
  have hij := h.lt_ij
  have hjk := h.le_jk
  obtain ⟨-, hx1, hy1⟩ := (gluePoints_east_iff P i).mp h.east_i
  have hne : ∃ a, Eligible P i j k a := by
    by_cases hvy : 0 ≤ pathPos P j 1 - pathPos P i 1
    · refine ⟨i + 1, le_rfl, by omega, by omega, ?_⟩
      have e : H4 P i j (pathPos P (i + 1)) = 4 * (pathPos P j 0 - pathPos P i 0) *
          pathPos P i 1 - 2 * (pathPos P j 1 - pathPos P i 1) := by
        unfold H4; rw [hx1, hy1]; ring
      rw [e]; linarith
    · refine ⟨j, by omega, hjk, hv, ?_⟩
      have e : H4 P i j (pathPos P j) = 4 * (pathPos P j 0 - pathPos P i 0) *
          pathPos P i 1 + 2 * (pathPos P j 1 - pathPos P i 1) := by
        unfold H4; ring
      rw [e]; linarith
  obtain ⟨a0, ha0⟩ := hne
  set E := (Finset.Icc (i + 1) k).filter (fun a => Eligible P i j k a) with hE
  have memE : ∀ a, a ∈ E ↔ Eligible P i j k a := by
    intro a
    rw [hE, Finset.mem_filter, Finset.mem_Icc]
    exact ⟨fun h => h.2, fun h => ⟨⟨h.lo, h.hi⟩, h⟩⟩
  obtain ⟨m0, hm0, hmin⟩ := E.exists_min_image (fun a => H4 P i j (pathPos P a))
    ⟨a0, (memE a0).mpr ha0⟩
  set E' := E.filter (fun a => H4 P i j (pathPos P a) = H4 P i j (pathPos P m0)) with hE'
  obtain ⟨m, hm, hmax⟩ := E'.exists_max_image (fun a => pathPos P a 0)
    ⟨m0, Finset.mem_filter.mpr ⟨hm0, rfl⟩⟩
  rw [hE', Finset.mem_filter] at hm
  refine ⟨m, (memE m).mp hm.1, fun a ha => ?_, fun a ha hH => ?_⟩
  · rw [hm.2]; exact hmin a ((memE a).mpr ha)
  · exact hmax a (Finset.mem_filter.mpr ⟨(memE a).mpr ha, hH.trans hm.2⟩)

/-- **Row 22 — Claim 3.5** (mrw. 944–950, S17/X10).  If `j < k` then `m₀ > i + 1`: otherwise
`P_{j+1} = P_{i+1} + P_iP_j` is eligible with the same `H₄` and lies further east.  (`j < k`
is the branch condition established by Claim 3.11, not a property of every shield.) -/
theorem IsShield.claim35 (h : IsShield S P i j k) (hjk : j < k) (hm : IsDominant P i j k m) :
    i + 1 < m := by
  have hv := h.vector_east
  obtain ⟨-, hx1, hy1⟩ := (gluePoints_east_iff P i).mp h.east_i
  obtain ⟨-, hxj, hyj⟩ := (gluePoints_east_iff P j).mp h.east_j
  by_contra hlt
  have hmi : m = i + 1 := by have := hm.eligible.lo; omega
  subst hmi
  have hH : H4 P i j (pathPos P (j + 1)) = H4 P i j (pathPos P (i + 1)) := by
    unfold H4; rw [hx1, hy1, hxj, hyj]; ring
  have hel : Eligible P i j k (j + 1) :=
    ⟨by have := h.lt_ij; omega, hjk, by omega, by rw [hH]; exact hm.eligible.below⟩
  have := hm.eastmost (j + 1) hel hH
  omega

/-- A south ray whose column is east of the start column of a south/north cut and which
avoids the cut lies strictly right of it (G1.18-cal with `d = south`). -/
theorem south_strictRight (κ : TwoEndedCut) (hd0 : κ.d0 = .negative)
    (hd1 : κ.d1 = .positive) {x : Point} (hX : κ.X0 ≤ x.1)
    (hoff : ∀ r : ℕ, ¬κ.OnCut (x.1, x.2 - r)) : κ.StrictRight x := by
  have hc : AxisSign.negative.coefficient = -1 := rfl
  have hoff' : ∀ n : ℕ, 1 ≤ n →
      ¬κ.OnCut (x.1, x.2 + 1 + AxisSign.negative.coefficient * (n : ℤ)) := by
    intro n hn
    have e : ((x.1, x.2 + 1 + AxisSign.negative.coefficient * (n : ℤ)) : Point) =
        (x.1, x.2 - ((n - 1 : ℕ) : ℤ)) :=
      Prod.ext rfl (by simp only [hc]; push_cast [Nat.cast_sub hn]; ring)
    rw [e]; exact hoff (n - 1)
  have hcal := κ.g1_18_cal (x.1, x.2 + 1) .negative (Or.inl hd0.symm) 1 (Or.inr rfl)
    (fun n => (x.1, x.2 + 1 + AxisSign.negative.coefficient * (n : ℤ))) (fun _ => rfl)
    hoff' 1 le_rfl
  have hx : ((x.1, x.2 + 1 + AxisSign.negative.coefficient * ((1 : ℕ) : ℤ)) : Point) = x :=
    Prod.ext rfl (by simp only [hc]; push_cast; ring)
  simp only at hcal
  rw [hx] at hcal
  refine hcal.2.2.mpr ?_
  have hF : κ.farCount .negative (x.1, x.2 + 1).1 = 1 := by
    unfold TwoEndedCut.farCount
    rw [(TwoEndedCut.ind_eq_one_iff _).mpr ⟨hd0, hX⟩,
      TwoEndedCut.ind_false _ (fun h => by have := h.1; rw [hd1] at this; cases this)]
    rfl
  rw [hF, (κ.g1_7.2.2.2.1) ⟨hd0, hd1⟩]
  rfl

/-- Points of bond `i` strictly between its midpoint and `P_{i+1}` are on no tile column. -/
theorem IsShield.embPt_i_col (h : IsShield S P i j k) {t : ℕ} (h1 : 4 * i + 2 ≤ t)
    (h2 : t < 4 * (i + 1)) (c : ℤ) : (embPt P t).1 ≠ 4 * c := by
  have hk := h.lt_len
  have hik := h.lt_ik
  obtain ⟨-, hx1, hy1⟩ := (gluePoints_east_iff P i).mp h.east_i
  have e := embPt_bond P (c := i) (by omega) (l := t - 4 * i) (by omega)
  rw [show 4 * i + (t - 4 * i) = t by omega] at e
  rw [e]
  rcases segPt_cases (pathPos_adjacent P (a := i) (by omega)) with ⟨a0, a1, ea⟩ | ⟨a0, a1, ea⟩ |
      ⟨a0, a1, ea⟩ | ⟨a0, a1, ea⟩ <;> rw [ea] <;> dsimp only <;> omega

theorem IsShield.cut_X0 (h : IsShield S P i j k) : h.cut.X0 = 4 * pathPos P i 0 + 2 := by
  have hk := h.lt_len
  have hik := h.lt_ik
  obtain ⟨-, hx1, -⟩ := (gluePoints_east_iff P i).mp h.east_i
  have e : h.cut.core.pt 0 =
      scale4Midpoint ((positionPath P).vertexAt i) ((positionPath P).vertexAt (i + 1)) :=
    glueCut_start
  rw [positionPath_vertexAt P (by omega), positionPath_vertexAt P (by omega)] at e
  unfold TwoEndedCut.X0
  rw [e]; simp only [scale4Midpoint, hx1]; ring

/-- A point on a tile column that is not a point of `E[P_{i+1..k}]` is off the cut `c`: the
other cut points lie on bond `i`, bond `k` or the two tails, all off the tile columns. -/
theorem IsShield.offCut_column (h : IsShield S P i j k) {x : Point} {c : ℤ}
    (hx : x.1 = 4 * c) (hcore : ∀ t, 4 * (i + 1) ≤ t → t ≤ 4 * k → embPt P t ≠ x) :
    ¬h.cut.OnCut x := by
  have hk := h.lt_len
  have hik := h.lt_ik
  obtain ⟨-, hx1, -⟩ := (gluePoints_east_iff P i).mp h.east_i
  have hkc := h.mid_k_col
  intro hon
  rcases glueCut_onCut hon with ⟨t, h1, h2, he⟩ | hr | hr
  · change embPt P t = x at he
    by_cases ht1 : t < 4 * (i + 1)
    · exact h.embPt_i_col h1 ht1 c (by rw [he, hx])
    · by_cases ht2 : t ≤ 4 * k
      · exact hcore t (by omega) ht2 he
      · exact h.embPt_k_col (by omega) h2 c (by rw [he, hx])
  · rw [onOpenRay_vert_iff, positionPath_vertexAt P (by omega),
      positionPath_vertexAt P (by omega)] at hr
    have := hr.1
    simp only [scale4Midpoint] at this
    omega
  · rw [onOpenRay_vert_iff, positionPath_vertexAt P (by omega), positionPath_vertexAt P hk] at hr
    have := hr.1
    simp only [scale4Midpoint] at this
    omega

/-- **Row 24 — Claim 3.7** (mrw. 982–988; G1.18 upward).  `L_{m₀}` lies in the workspace `C`;
every point of `L_{m₀}` other than `pos(P_{m₀})` is strictly right of `c`. -/
theorem IsShield.claim37 (h : IsShield S P i j k) (hm : IsDominant P i j k m) :
    domRay P m ⊆ h.workspace ∧
      ∀ x ∈ domRay P m, x ≠ scale4Position (pathPos P m) → h.cut.StrictRight x := by
  have hk := h.lt_len
  have hme := hm.eligible
  have hlo := hme.lo
  have hhi := hme.hi
  have h36 := (h.claim36 hm).1
  have offR : ∀ x ∈ domRay P m, x ≠ scale4Position (pathPos P m) → ¬h.cut.OnCut x := by
    intro x hx hne
    exact h.offCut_column hx.1
      (fun t h1 h2 he => hne (by rw [← he]; exact h36 t h1 h2 (by rw [he]; exact hx)))
  have right : ∀ x ∈ domRay P m, x ≠ scale4Position (pathPos P m) → h.cut.StrictRight x := by
    intro x hx hne
    have hy : x.2 < 4 * pathPos P m 1 := by
      rcases lt_or_eq_of_le hx.2 with hy | hy
      · exact hy
      · exact absurd (Prod.ext hx.1 hy) hne
    refine south_strictRight h.cut rfl rfl (by rw [h.cut_X0, hx.1]; have := hme.east; omega)
      (fun r => offR _ ⟨hx.1, by dsimp only; omega⟩ (fun e => by
        have := congrArg Prod.snd e; simp only [scale4Position] at this; omega))
  refine ⟨fun x hx => ?_, right⟩
  by_cases hne : x = scale4Position (pathPos P m)
  · left
    rw [hne, ← embPt_tile P (by omega)]
    exact glueCut_onCut_core (by omega) (by omega)
  · exact Or.inr (right x hx hne)

theorem IsShield.dominantCut_X0 (h : IsShield S P i j k) (hm : IsDominant P i j k m) :
    (h.dominantCut hm).X0 = 4 * pathPos P m 0 := by
  have hk := h.lt_len
  have hhi := hm.eligible.hi
  show ((h.domCore hm).pt 0).1 = _
  rw [h.domCore_pt hm (Nat.zero_le _), add_zero, embPt_tile P (by omega)]
  rfl

/-- Cut points of `c^{m₀}`. -/
theorem IsShield.dominantCut_onCut (h : IsShield S P i j k) (hm : IsDominant P i j k m)
    {p : Point} (hp : (h.dominantCut hm).OnCut p) :
    (∃ t ≤ 4 * (k - m) + 2, embPt P (4 * m + t) = p) ∨
      (p.1 = 4 * pathPos P m 0 ∧ p.2 < 4 * pathPos P m 1) ∨
      OnOpenRay (scale4Midpoint (pathPos P k) (pathPos P (k + 1))) north p := by
  have hk := h.lt_len
  have hhi := hm.eligible.hi
  rcases ((h.dominantCut hm).onCut_iff p).mp hp with ⟨t, ht, rfl⟩ | h0 | h1
  · left
    have ht' : t ≤ 4 * (k - m) + 2 := by
      have := h.domCore_len hm; unfold TwoEndedCut.m at ht; simp only [dominantCut] at ht; omega
    exact ⟨t, ht', (h.domCore_pt hm ht').symm⟩
  · right; left
    have := onRay0_onOpenRay _ h0
    rw [onOpenRay_vert_iff] at this
    have e : (h.dominantCut hm).core.pt 0 = scale4Position (pathPos P m) := by
      show (h.domCore hm).pt 0 = _
      rw [h.domCore_pt hm (Nat.zero_le _), add_zero, embPt_tile P (by omega)]
    rw [e] at this
    obtain ⟨h1, h2⟩ := this
    have hc : AxisSign.negative.coefficient = -1 := rfl
    simp only [dominantCut, hc, scale4Position] at h2
    exact ⟨h1, by omega⟩
  · right; right
    have := onRay1_onOpenRay _ h1
    have e : (h.dominantCut hm).core.pt (h.dominantCut hm).m =
        scale4Midpoint (pathPos P k) (pathPos P (k + 1)) := by
      show (h.domCore hm).pt (h.domCore hm).len = _
      rw [h.domCore_len, h.domCore_pt hm le_rfl,
        show 4 * m + (4 * (k - m) + 2) = 4 * k + 2 by omega, embPt_bond P hk (by norm_num),
        segPt_two]
    rw [e] at this
    exact this

/-- **Row 27 — Claim 3.9** (mrw. 1082–1095; G1.18).  For every integer `n > 0`,
`L_{m₀} + n·P_iP_j` lies in `C⁺`; in fact it is strictly right of both `c` and `c^{m₀}`. -/
theorem IsShield.claim39 (h : IsShield S P i j k) (hm : IsDominant P i j k m) (n : ℕ)
    (hn : 0 < n) : domRayShift P i j m n ⊆ h.cPlus hm := by
  have hk := h.lt_len
  have hv := h.vector_east
  have hme := hm.eligible
  have hlo := hme.lo
  have hhi := hme.hi
  have hmx := hme.east
  have hkc := h.mid_k_col
  have h36 := (h.claim36 hm).2 n hn
  have hnv : 0 < (n : ℤ) * (pathPos P j 0 - pathPos P i 0) := mul_pos (by omega) (by omega)
  have shift : ∀ x ∈ domRayShift P i j m n, ∀ r : ℕ, ((x.1, x.2 - r) : Point) ∈
      domRayShift P i j m n := fun x hx r => ⟨hx.1, by dsimp only; have := hx.2; omega⟩
  have offc : ∀ x ∈ domRayShift P i j m n, ¬h.cut.OnCut x := fun x hx =>
    h.offCut_column hx.1 (fun t h1 h2 he => h36 t h1 h2 (by rw [he]; exact hx))
  have offd : ∀ x ∈ domRayShift P i j m n, ¬(h.dominantCut hm).OnCut x := by
    intro x hx hon
    rcases h.dominantCut_onCut hm hon with ⟨t, ht, he⟩ | ⟨h1, -⟩ | h1
    · by_cases h4 : 4 * m + t ≤ 4 * k
      · exact h36 (4 * m + t) (by omega) h4 (by rw [he]; exact hx)
      · exact h.embPt_k_col (t := 4 * m + t) (by omega) (by omega) _ (by rw [he]; exact hx.1)
    · have := hx.1; rw [h1] at this; linarith
    · have := hx.1
      rw [onOpenRay_north_iff] at h1
      rw [h1.1] at this; simp only [scale4Midpoint] at this; omega
  intro x hx
  refine ⟨Or.inr (south_strictRight h.cut rfl rfl
      (by rw [h.cut_X0, hx.1]; linarith) (fun r => offc _ (shift x hx r))),
    Or.inr (south_strictRight (h.dominantCut hm) rfl rfl
      (by rw [h.dominantCut_X0, hx.1]; linarith) (fun r => offd _ (shift x hx r)))⟩

theorem not_strictLeft_strictRight (κ : TwoEndedCut) {p : Point} (h1 : κ.StrictLeft p)
    (h2 : κ.StrictRight p) : False := by
  have hz : ∀ a : ZMod 2, a ≠ a + 1 := by decide
  exact hz _ (h1.2.symm.trans h2.2)

/-- A unit segment meeting a glue column `4c + 2` is horizontal, with endpoints in the tile
columns `c` and `c + 1`, and the contact is its midpoint row. -/
theorem hits_glueColumn {A B : Position 2} (hAB : Adjacent A B) {x : Point}
    (hx : SegmentHits (A, B) x) {c : ℤ} (hc : x.1 = 4 * c + 2) :
    B 1 = A 1 ∧ x.2 = 4 * A 1 ∧ ((A 0 = c ∧ B 0 = c + 1) ∨ (A 0 = c + 1 ∧ B 0 = c)) := by
  obtain ⟨l, hl, rfl⟩ := (segmentHits_iff hAB x).mp hx
  rcases segPt_cases hAB with ⟨a0, a1, ea⟩ | ⟨a0, a1, ea⟩ | ⟨a0, a1, ea⟩ | ⟨a0, a1, ea⟩ <;>
    rw [ea] at hc ⊢ <;> dsimp only at hc ⊢ <;> omega

/-- **Row 25 (NEW-21, S19/X11): the visibility lift.**  In the prefix normal form
`|P| = k + 2` (mrw. 750–751), a horizontal glue with an end at `pos(P_{m₀})` is visible from the
south against `O(P,σ)`.  A blocking segment would have an end `Z` on `L_{m₀}` below `P_{m₀}`;
`Z` is strictly right of `c` (Claim 3.7), so it is neither a seed tile nor a tile of `P_{0..i}`
(Claim 3.3), not a tile of `P_{i+1..k}` (Claim 3.6), and if `Z = P_{k+1}` the blocking segment
is glue `k`, whose north ray would then meet the lifted glue (the exceptional final bond). -/
theorem IsShield.dominant_lift (h : IsShield S P i j k) (hP : ProduciblePath S P)
    (hlen : P.nodes.length = k + 2) (hm : IsDominant P i j k m) {n : ℕ}
    (hn : n + 1 < P.nodes.length)
    (hend : pathPos P n = pathPos P m ∨ pathPos P (n + 1) = pathPos P m)
    (hhor : pathPos P (n + 1) 1 = pathPos P n 1) : GlueVisible S P n south := by
  have hk := h.lt_len
  have hme := hm.eligible
  have hlo := hme.lo
  have hhi := hme.hi
  have h33 := h.claim33 hP
  have h37 := (h.claim37 hm).2
  have h36 := (h.claim36 hm).1
  have right : ∀ Z : Position 2, Z 0 = pathPos P m 0 → Z 1 < pathPos P m 1 →
      h.cut.StrictRight (scale4Position Z) := by
    intro Z h0 h1
    refine h37 _ ⟨by simp only [scale4Position]; rw [h0], by simp only [scale4Position]; omega⟩ ?_
    intro e; have := congrArg Prod.snd e; simp only [scale4Position] at this; omega
  have notSeed : ∀ Z : Position 2, Z 0 = pathPos P m 0 → Z 1 < pathPos P m 1 →
      Z ∉ S.seed.support :=
    fun Z h0 h1 hZ => not_strictLeft_strictRight h.cut (h33.1 Z hZ) (right Z h0 h1)
  have notPath : ∀ t ≤ k, ∀ Z : Position 2, Z 0 = pathPos P m 0 → Z 1 < pathPos P m 1 →
      pathPos P t ≠ Z := by
    intro t ht Z h0 h1 e
    by_cases hti : t ≤ i
    · exact not_strictLeft_strictRight h.cut (h33.2 t hti) (by rw [e]; exact right Z h0 h1)
    · have hin : embPt P (4 * t) ∈ domRay P m := by
        rw [embPt_tile P (by omega), e]
        exact ⟨by simp only [scale4Position]; rw [h0], by simp only [scale4Position]; omega⟩
      have h2 := h36 (4 * t) (by omega) (by omega) hin
      rw [embPt_tile P (by omega), e] at h2
      have := congrArg Prod.snd h2; simp only [scale4Position] at this; omega
  have hymn : pathPos P n 1 = pathPos P m 1 := by
    rcases hend with e | e
    · rw [e]
    · rw [← hhor, e]
  have hxm : pathPos P n 0 = pathPos P m 0 ∨ pathPos P (n + 1) 0 = pathPos P m 0 := by
    rcases hend with e | e
    · left; rw [e]
    · right; rw [e]
  have hadjn := pathPos_adjacent P hn
  obtain ⟨c, hc1, hc2⟩ : ∃ c : ℤ, 2 * (pathPos P n 0 + pathPos P (n + 1) 0) = 4 * c + 2 ∧
      (c = pathPos P m 0 ∨ c + 1 = pathPos P m 0) := by
    rcases adjacent_coords hadjn with ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩
    · exact ⟨pathPos P n 0, by omega, by omega⟩
    · exact ⟨pathPos P (n + 1) 0, by omega, by omega⟩
    · omega
    · omega
  refine ⟨hn, ?_⟩
  intro s hs x hray hhit
  rw [onOpenRay_south_iff] at hray
  simp only [scale4Midpoint] at hray
  obtain ⟨hx1, hx2⟩ := hray
  have hadj := obstacles_adjacent S P s hs
  obtain ⟨hAB1, hxy, hAB⟩ := hits_glueColumn hadj hhit (c := c) (by rw [hx1]; exact hc1)
  have hy' : s.1 1 < pathPos P m 1 := by omega
  have hy'' : s.2 1 < pathPos P m 1 := by omega
  have hZ : s.1 0 = pathPos P m 0 ∨ s.2 0 = pathPos P m 0 := by omega
  rcases hs with (hs | hs) | hs
  · obtain ⟨c', hc', hseq⟩ := (positionPath P).mem_bonds_iff.mp hs
    rw [positionPath_length] at hc'
    have e1 : (positionPath P).vertices[c'] = pathPos P c' := by
      rw [← LatticePath.vertexAt_eq _ (by rw [positionPath_length]; omega),
        positionPath_vertexAt P (by omega)]
    have e2 : (positionPath P).vertices[c' + 1] = pathPos P (c' + 1) := by
      rw [← LatticePath.vertexAt_eq _ (by rw [positionPath_length]; omega),
        positionPath_vertexAt P (by omega)]
    rw [e1, e2] at hseq
    subst hseq
    dsimp only at hZ hy' hy'' hAB hAB1 hxy hhit
    rcases hZ with hZ | hZ
    · exact notPath c' (by omega) _ hZ hy' rfl
    · by_cases hck : c' + 1 ≤ k
      · exact notPath (c' + 1) hck _ hZ hy'' rfl
      · have hck' : c' = k := by omega
        subst hck'
        apply h.vis_k.2 _ (pathObstacles_subset S P (bond_mem P hn)) _ _ (hits_mid hadjn)
        rw [onOpenRay_north_iff]
        simp only [scale4Midpoint]
        constructor <;> omega
  · obtain ⟨-, hs1, hs2⟩ := hs
    rcases hZ with hZ | hZ
    · exact notSeed _ hZ hy' hs1
    · exact notSeed _ hZ hy'' hs2
  · obtain ⟨hs0, -, hs2⟩ := hs
    rcases hZ with hZ | hZ
    · exact notPath 0 (Nat.zero_le _) _ hZ hy' (by rw [pathPos_zero, hs0])
    · exact notSeed _ hZ hy'' hs2

theorem IsShield.hlast (h : IsShield S P i j k) (hlen : P.nodes.length = k + 2) :
    GlueVisible S P (P.nodes.length - 2) north := by
  rw [hlen, show k + 2 - 2 = k by omega]; exact h.vis_k

/-- **Row 25, outgoing glue** (Claim 3.8 cases 1, 2): `glue(P_{m₀} P_{m₀+1})` points east or
north. -/
theorem IsShield.dominant_out (h : IsShield S P i j k) (hP : ProduciblePath S P)
    (hlen : P.nodes.length = k + 2) (hm : IsDominant P i j k m) :
    (pathPos P (m + 1) 0 = pathPos P m 0 + 1 ∧ pathPos P (m + 1) 1 = pathPos P m 1) ∨
      (pathPos P (m + 1) 0 = pathPos P m 0 ∧ pathPos P (m + 1) 1 = pathPos P m 1 + 1) := by
  have hk := h.lt_len
  have hme := hm.eligible
  have hlo := hme.lo
  have hhi := hme.hi
  have hkh : pathPos P (k + 1) 1 = pathPos P k 1 :=
    horizontal_of_visible (pathPos_adjacent P hk) (bond_mem P hk) h.vis_k.path
  rcases adjacent_coords (pathPos_adjacent P (a := m) (by omega)) with ⟨h0, h1⟩ | ⟨h0, h1⟩ |
      ⟨h0, h1⟩ | ⟨h0, h1⟩
  · exact Or.inl ⟨h0, h1⟩
  · exfalso
    have hv := h.dominant_lift hP hlen hm (n := m) (by omega) (Or.inl rfl) h1
    have := (lemma23_east S P (h.hlast hlen) h.vis_i hv h.east_i hme.east).2
    rw [gluePoints_east_iff] at this
    omega
  · exact Or.inr ⟨h0, h1⟩
  · exfalso
    by_cases hmk : m = k
    · subst hmk; omega
    · have hin : embPt P (4 * (m + 1)) ∈ domRay P m := by
        rw [embPt_tile P (by omega)]
        exact ⟨by simp only [scale4Position]; rw [h0], by simp only [scale4Position]; omega⟩
      have h2 := (h.claim36 hm).1 (4 * (m + 1)) (by omega) (by omega) hin
      rw [embPt_tile P (by omega)] at h2
      have := congrArg Prod.snd h2; simp only [scale4Position] at this; omega

/-- **Row 25, incoming glue** (Claim 3.8 case 4): `P_{m₀−1}` is west of `P_{m₀}` (glue
`m₀ − 1` points east) or north of it. -/
theorem IsShield.dominant_in (h : IsShield S P i j k) (hP : ProduciblePath S P)
    (hlen : P.nodes.length = k + 2) (hm : IsDominant P i j k m) :
    (pathPos P (m - 1) 0 = pathPos P m 0 - 1 ∧ pathPos P (m - 1) 1 = pathPos P m 1) ∨
      (pathPos P (m - 1) 0 = pathPos P m 0 ∧ pathPos P (m - 1) 1 = pathPos P m 1 + 1) := by
  have hk := h.lt_len
  have hme := hm.eligible
  have hlo := hme.lo
  have hhi := hme.hi
  obtain ⟨-, hx1, hy1⟩ := (gluePoints_east_iff P i).mp h.east_i
  by_cases hmi : m = i + 1
  · subst hmi
    left
    simp only [Nat.add_sub_cancel]
    omega
  · have e : m - 1 + 1 = m := by omega
    have hadj := pathPos_adjacent P (a := m - 1) (by omega)
    rw [e] at hadj
    rcases adjacent_coords hadj with ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩
    · exact Or.inl ⟨by omega, by omega⟩
    · exfalso
      have hv := h.dominant_lift hP hlen hm (n := m - 1) (by omega) (Or.inr (by rw [e]))
        (by rw [e]; exact h1)
      have := (lemma23_east S P (h.hlast hlen) h.vis_i hv h.east_i
        (by have := hme.east; omega)).2
      rw [gluePoints_east_iff, e] at this
      omega
    · exfalso
      have hin : embPt P (4 * (m - 1)) ∈ domRay P m := by
        rw [embPt_tile P (by omega)]
        exact ⟨by simp only [scale4Position]; omega, by simp only [scale4Position]; omega⟩
      have h2 := (h.claim36 hm).1 (4 * (m - 1)) (by omega) (by omega) hin
      rw [embPt_tile P (by omega)] at h2
      have := congrArg Prod.snd h2; simp only [scale4Position] at this; omega
    · exact Or.inr ⟨by omega, by omega⟩

/-- **Row 25 — Claim 3.8** (mrw. 990–1037, S19/X11), in the prefix normal form
`|P| = k + 2`.  If `m₀ > j`, then `L_{m₀}` is strictly east of `l^j` (`x_j < x_{m₀}`, i.e.
`4x_j + 2 < 4x_{m₀}`), and `(L_{m₀} + P_jP_i) ∩ E[P_{i+1..k}] ⊆ {L_{m₀}(0) + P_jP_i}`. -/
theorem IsShield.claim38 (h : IsShield S P i j k) (hP : ProduciblePath S P)
    (hlen : P.nodes.length = k + 2) (hm : IsDominant P i j k m) (hmj : j < m) :
    pathPos P j 0 < pathPos P m 0 ∧
      ∀ t, 4 * (i + 1) ≤ t → t ≤ 4 * k → embPt P t ∈ domRayShift P i j m (-1) →
        embPt P t = (4 * (pathPos P m 0 - (pathPos P j 0 - pathPos P i 0)),
          4 * (pathPos P m 1 - (pathPos P j 1 - pathPos P i 1))) := by
  have hk := h.lt_len
  have hij := h.lt_ij
  have hv := h.vector_east
  have hme := hm.eligible
  have hlo := hme.lo
  have hhi := hme.hi
  have hlast := h.hlast hlen
  have east : pathPos P j 0 < pathPos P m 0 := by
    by_contra hle
    rcases h.dominant_out hP hlen hm with ⟨h0, h1⟩ | ⟨h0, h1⟩
    · have hvm := h.dominant_lift hP hlen hm (n := m) (by omega) (Or.inl rfl) h1
      have hem : GluePoints P m east := (gluePoints_east_iff P m).mpr ⟨by omega, h0, h1⟩
      rcases lt_or_eq_of_le (not_lt.mp hle) with hlt | heq
      · have := (lemma23_east S P hlast hvm h.vis_j hem hlt).1
        omega
      · have col := south_visible_column_ne (positionPath P) (a := m) (b := j)
          (by rw [positionPath_length]; omega) (by rw [positionPath_length]; omega)
          hvm.lattice h.vis_j.lattice
        rw [positionPath_vertexAt P (by omega), positionPath_vertexAt P (by omega),
          positionPath_vertexAt P (by omega), positionPath_vertexAt P (by omega)] at col
        obtain ⟨-, hj0, -⟩ := (gluePoints_east_iff P j).mp h.east_j
        have := col (by simp only [scale4Midpoint]; omega)
        omega
    · rcases h.dominant_in hP hlen hm with ⟨g0, g1⟩ | ⟨g0, g1⟩
      · have e : m - 1 + 1 = m := by omega
        have hvm := h.dominant_lift hP hlen hm (n := m - 1) (by omega) (Or.inr (by rw [e]))
          (by rw [e]; exact g1.symm)
        have hem : GluePoints P (m - 1) east :=
          (gluePoints_east_iff P (m - 1)).mpr ⟨by omega, by rw [e]; omega, by rw [e]; omega⟩
        have := (lemma23_east S P hlast hvm h.vis_j hem (by omega)).1
        omega
      · have := pathPos_inj P (a := m - 1) (b := m + 1) (by omega) (by omega)
          (position2_ext (by omega) (by omega))
        omega
  refine ⟨east, ?_⟩
  rintro t h1 h2 ⟨hx, hy⟩
  obtain ⟨T, hT1, hT2, hxT, hyT1, hyT2⟩ := embPt_column P (a := i + 1) hk h1 h2
    (c := pathPos P m 0 - (pathPos P j 0 - pathPos P i 0)) (by rw [hx]; ring)
  have hD : 0 ≤ (pathPos P j 0 - pathPos P i 0) *
      (pathPos P m 1 - (pathPos P j 1 - pathPos P i 1) - pathPos P T 1) :=
    mul_nonneg (by omega) (by linarith)
  have e : H4 P i j (pathPos P T) = H4 P i j (pathPos P m) -
      4 * ((pathPos P j 0 - pathPos P i 0) *
        (pathPos P m 1 - (pathPos P j 1 - pathPos P i 1) - pathPos P T 1)) := by
    unfold H4; rw [hxT]; ring
  have hel : Eligible P i j k T :=
    ⟨hT1, hT2, by rw [hxT]; omega, by have := hme.below; linarith⟩
  have hlow := hm.lowest T hel
  have hz : (pathPos P j 0 - pathPos P i 0) *
      (pathPos P m 1 - (pathPos P j 1 - pathPos P i 1) - pathPos P T 1) = 0 := by linarith
  rcases mul_eq_zero.mp hz with hz | hz
  · omega
  · refine Prod.ext (by rw [hx]; ring) ?_
    simp only at hy ⊢
    linarith

/-- **Row 26, the `C⁻` part** (mrw. 1052–1053), in the prefix normal form `|P| = k + 2`.
Every tile of `P_{i+1..m₀}` lies in `C⁻`; the tiles before `P_{m₀}` are strictly left of
`c^{m₀}`.  The micro point of `E[P]` just before `pos(P_{m₀})` is strictly left of `c^{m₀}`
by the local shape at `P_{m₀}` (incoming from the west or the north, outgoing east or north,
`dominant_in`/`dominant_out`), and the micro walk back to `P_a` avoids `c^{m₀}`. -/
theorem IsShield.split_minus (h : IsShield S P i j k) (hP : ProduciblePath S P)
    (hlen : P.nodes.length = k + 2) (hm : IsDominant P i j k m) :
    ∀ a, i + 1 ≤ a → a ≤ m → scale4Position (pathPos P a) ∈ h.cMinus hm ∧
      (a < m → (h.dominantCut hm).StrictLeft (scale4Position (pathPos P a))) := by
  have hk := h.lt_len
  have hme := hm.eligible
  have hlo := hme.lo
  have hhi := hme.hi
  have h36 := (h.claim36 hm).1
  have hWlen : MicroPath.len (microWalk (positionPath P)) = 4 * (k + 1) := by
    unfold MicroPath.len; rw [microWalk_length, positionPath_length]; omega
  have Winj : ∀ t t', t ≤ 4 * (k + 1) → t' ≤ 4 * (k + 1) → embPt P t = embPt P t' → t = t' :=
    fun t t' ht ht' e => (e4_micro (positionPath P)).2.2.2 t t'
      (by rw [positionPath_length]; omega) (by rw [positionPath_length]; omega) e
  have hm4 : embPt P (4 * m) = scale4Position (pathPos P m) := embPt_tile P (by omega)
  have offW : ∀ t, 4 * (i + 1) ≤ t → t < 4 * m → ¬(h.dominantCut hm).OnCut (embPt P t) := by
    intro t h1 h2 hon
    rcases h.dominantCut_onCut hm hon with ⟨t', ht', he⟩ | ⟨hx1, hx2⟩ | hr
    · have := Winj _ _ (by omega) (by omega) he; omega
    · have h3 := h36 t h1 (by omega) ⟨hx1, hx2.le⟩
      rw [← hm4] at h3
      have := Winj _ _ (by omega) (by omega) h3; omega
    · obtain ⟨s, hs, hhit⟩ := microWalk_hits (positionPath P)
        (by rw [positionPath_length]; omega) (t := t) (by rw [positionPath_length]; omega)
      exact h.vis_k.2 s (pathObstacles_subset S P hs) _ hr hhit
  intro a ha1 ha2
  by_cases ham : a = m
  · subst ham
    exact ⟨Or.inr ⟨rfl, le_rfl⟩, fun h => absurd h (lt_irrefl _)⟩
  have ham' : a < m := lt_of_le_of_ne ha2 ham
  -- the germ at `4m − 1`
  have hcore0 : (h.dominantCut hm).core.pt 0 = scale4Position (pathPos P m) := by
    show (h.domCore hm).pt 0 = _
    rw [h.domCore_pt hm (Nat.zero_le _), add_zero, hm4]
  have hc0 : (h.dominantCut hm).cutPt 0 = scale4Position (pathPos P m) := by
    have e2 := (h.dominantCut hm).cutPt_nat (x := 0) (by omega)
    simp only [Nat.cast_zero] at e2
    rw [e2, hcore0]
  have hoff := offW (4 * m - 1) (by omega) (by omega)
  have hin := h.dominant_in hP hlen hm
  have hgerm : (h.dominantCut hm).StrictLeft (embPt P (4 * m - 1)) := by
    refine ⟨hoff, ?_⟩
    have epre : embPt P (4 * m - 1) = segPt (pathPos P (m - 1)) (pathPos P m) 3 := by
      have := embPt_bond P (c := m - 1) (by omega) (l := 3) (by norm_num)
      rw [show 4 * (m - 1) + 3 = 4 * m - 1 by omega, show m - 1 + 1 = m by omega] at this
      exact this
    rcases hin with ⟨g0, g1⟩ | ⟨g0, g1⟩
    · -- from the west: the left cell of the incoming tail step
      have hcm1 : (h.dominantCut hm).cutPt (-1) =
          (4 * pathPos P m 0, 4 * pathPos P m 1 - 1) := by
        have e1 := (h.dominantCut hm).cutPt_ray0' 1
        have hd : (h.dominantCut hm).d0.coefficient = -1 := rfl
        rw [hd] at e1
        simp only [Nat.cast_one, mul_one] at e1
        rw [e1]
        have hy0 : (h.dominantCut hm).y0 = 4 * pathPos P m 1 := by
          unfold TwoEndedCut.y0; rw [hcore0]; rfl
        refine Prod.ext (h.dominantCut_X0 hm) ?_
        show (h.dominantCut hm).y0 + -1 = _
        rw [hy0]; ring
      have hcell : leftCell ((h.dominantCut hm).cutPt (-1)) ((h.dominantCut hm).cutPt 0) =
          (4 * pathPos P m 0 - 1, 4 * pathPos P m 1 - 1) := by
        have hc0' : (h.dominantCut hm).cutPt 0 = (4 * pathPos P m 0, 4 * pathPos P m 1) := hc0
        rw [hcm1, hc0']
        unfold leftCell
        rw [if_neg (by dsimp only; omega), if_neg (by dsimp only; omega),
          if_pos (by dsimp only; constructor <;> omega)]
      have hinc : CellIncident (embPt P (4 * m - 1))
          (4 * pathPos P m 0 - 1, 4 * pathPos P m 1 - 1) := by
        rw [epre]
        rcases segPt_cases (pathPos_adjacent P (a := m - 1) (by omega)) with
          ⟨a0, a1, ea⟩ | ⟨a0, a1, ea⟩ | ⟨a0, a1, ea⟩ | ⟨a0, a1, ea⟩ <;>
          rw [show m - 1 + 1 = m by omega] at a0 a1 ea <;>
          rw [ea] <;> unfold CellIncident <;> dsimp only <;> omega
      rw [(h.dominantCut hm).leftValue_eq, hcell, (h.dominantCut hm).g1_5.2.1 _ hoff _ hinc]
    · -- from the north: the outgoing glue points east, left cell of the first core step
      have hout : pathPos P (m + 1) 0 = pathPos P m 0 + 1 ∧
          pathPos P (m + 1) 1 = pathPos P m 1 := by
        rcases h.dominant_out hP hlen hm with ho | ⟨o0, o1⟩
        · exact ho
        · exfalso
          have := pathPos_inj P (a := m - 1) (b := m + 1) (by omega) (by omega)
            (position2_ext (by omega) (by omega))
          omega
      have hc1 : (h.dominantCut hm).cutPt 1 = (4 * pathPos P m 0 + 1, 4 * pathPos P m 1) := by
        have e2 := (h.dominantCut hm).cutPt_nat (x := 1)
          (by show 1 ≤ (h.domCore hm).len; rw [h.domCore_len]; omega)
        simp only [Nat.cast_one] at e2
        rw [e2]
        show (h.domCore hm).pt 1 = _
        rw [h.domCore_pt hm (by omega), embPt_bond P (c := m) (by omega) (by norm_num)]
        simp only [segPt, hout.1, hout.2, Nat.cast_one, one_mul, Prod.mk.injEq]
        constructor <;> ring
      have hstep := (h.dominantCut hm).g1_8.1 ((h.dominantCut hm).cutPt 0)
        ((h.dominantCut hm).cutPt 1) ⟨0, rfl, by norm_num⟩
      have hcell : leftCell ((h.dominantCut hm).cutPt 0) ((h.dominantCut hm).cutPt 1) =
          (4 * pathPos P m 0, 4 * pathPos P m 1) := by
        have hc0' : (h.dominantCut hm).cutPt 0 = (4 * pathPos P m 0, 4 * pathPos P m 1) := hc0
        rw [hc1, hc0']
        unfold leftCell
        rw [if_pos (by dsimp only; constructor <;> omega)]
      have hinc : CellIncident (embPt P (4 * m - 1)) (4 * pathPos P m 0, 4 * pathPos P m 1) := by
        rw [epre]
        rcases segPt_cases (pathPos_adjacent P (a := m - 1) (by omega)) with
          ⟨a0, a1, ea⟩ | ⟨a0, a1, ea⟩ | ⟨a0, a1, ea⟩ | ⟨a0, a1, ea⟩ <;>
          rw [show m - 1 + 1 = m by omega] at a0 a1 ea <;>
          rw [ea] <;> unfold CellIncident <;> dsimp only <;> omega
      rw [← hstep.1, hcell, (h.dominantCut hm).g1_5.2.1 _ hoff _ hinc]
  -- walk back to `P_a`
  have hw := (h.dominantCut hm).pointParity_walk (fun r => embPt P (4 * a + r))
    (4 * m - 1 - 4 * a)
    (fun r hr => (microWalk (positionPath P)).pt_unitStep (n := 4 * a + r) (by rw [hWlen]; omega))
    (fun r hr => offW _ (by omega) (by omega)) _ le_rfl
  simp only [add_zero] at hw
  rw [show 4 * a + (4 * m - 1 - 4 * a) = 4 * m - 1 by omega] at hw
  have hleft : (h.dominantCut hm).StrictLeft (scale4Position (pathPos P a)) := by
    rw [← embPt_tile P (by omega)]
    exact ⟨offW _ (by omega) (by omega), by rw [← hw]; exact hgerm.2⟩
  refine ⟨Or.inl ⟨?_, fun hp => not_closedRight_of_strictLeft _ hleft hp.2⟩, fun _ => hleft⟩
  rw [← embPt_tile P (by omega)]
  exact Or.inl (glueCut_onCut_core (by omega) (by omega))

end Rows

end MRW20

end Tile



end

-- source: Tile.MRW20.JK
section

namespace Tile

namespace MRW20

open Geometry Geometry.Planar ATAM ATAM.Paths

variable {Label : Type*} [DecidableEq Label]

/-- The `x`-coordinate of a point of the copy `B_c` of the pump word. -/
theorem pumpBlock_x {law : Model.InteractionLaw (GluePort Label)} (P : TypedPath 2 law)
    {i j : ℕ} (hij : i < j) (hj : j < P.nodes.length) {c : ℕ} {x : Position 2}
    (hx : x ∈ P.pumpBlock i j hij hj c) :
    ∃ ρ < j - i, x 0 = pathPos P (i + 1 + ρ) 0 + c * (pathPos P j 0 - pathPos P i 0) := by
  obtain ⟨ρ, hρ, rfl⟩ := hx
  refine ⟨ρ, hρ, ?_⟩
  rw [P.pumpWord_eq i j hij hj c ρ hρ, pathPos_eq_getElem P (n := i + 1 + ρ) (by omega),
    pathPos_eq_getElem P hj, pathPos_eq_getElem P (n := i) (by omega)]
  simp only [Node.translate, Position.translate, TypedPath.pumpVector, Pi.add_apply,
    Pi.smul_apply, Pi.sub_apply, nsmul_eq_mul]
  ring

section JK

variable {S : System 2 Label} {P : TypedPath 2 S.glue.interactionLaw} {i j : ℕ}

/-- No segment of `O(P,σ)` crosses the glue column of `j` except on the row of glue `j`
(for a shield `(i, j, j)`: glue `j` is visible from the south and from the north). -/
theorem IsShield.no_cross_j (h : IsShield S P i j j) {A B : Position 2}
    (hs : (A, B) ∈ obstacles S P)
    (hx : (A 0 = pathPos P j 0 ∧ B 0 = pathPos P j 0 + 1) ∨
      (A 0 = pathPos P j 0 + 1 ∧ B 0 = pathPos P j 0))
    (hAB : B 1 = A 1) : A 1 = pathPos P j 1 := by
  obtain ⟨-, hx1, hy1⟩ := (gluePoints_east_iff P j).mp h.east_j
  have hmid : SegmentHits (A, B) (scale4Midpoint A B) := hits_mid (obstacles_adjacent S P _ hs)
  rcases lt_trichotomy (A 1) (pathPos P j 1) with hlt | heq | hgt
  · exfalso
    exact h.vis_j.2 _ hs _ ((onOpenRay_south_iff _ _).mpr
      ⟨by simp only [scale4Midpoint]; omega, by simp only [scale4Midpoint]; omega⟩) hmid
  · exact heq
  · exfalso
    exact h.vis_k.2 _ hs _ ((onOpenRay_north_iff _ _).mpr
      ⟨by simp only [scale4Midpoint]; omega, by simp only [scale4Midpoint]; omega⟩) hmid

/-- No bond of `P_{i+1..j}` crosses the glue column of `i` (south: visibility of glue `i`;
north: condition 3 of Definition 7, the translated ray starting at `l^i(0)`; on the row:
simplicity). -/
theorem IsShield.no_cross_i (h : IsShield S P i j j) {n : ℕ} (hn1 : i + 1 ≤ n) (hn2 : n < j)
    (hx : (pathPos P n 0 = pathPos P i 0 ∧ pathPos P (n + 1) 0 = pathPos P i 0 + 1) ∨
      (pathPos P n 0 = pathPos P i 0 + 1 ∧ pathPos P (n + 1) 0 = pathPos P i 0)) : False := by
  have hk := h.lt_len
  obtain ⟨-, hxi, hyi⟩ := (gluePoints_east_iff P i).mp h.east_i
  obtain ⟨-, hxj, hyj⟩ := (gluePoints_east_iff P j).mp h.east_j
  have hadj := pathPos_adjacent P (a := n) (by omega)
  have hrow : pathPos P (n + 1) 1 = pathPos P n 1 := by
    rcases adjacent_coords hadj with ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ <;> omega
  have hmid := hits_mid hadj
  rcases lt_trichotomy (pathPos P n 1) (pathPos P i 1) with hlt | heq | hgt
  · exact h.vis_i.2 _ (pathObstacles_subset S P (bond_mem P (by omega))) _
      ((onOpenRay_south_iff _ _).mpr ⟨by simp only [scale4Midpoint]; omega,
        by simp only [scale4Midpoint]; omega⟩) hmid
  · rcases hx with ⟨h0, h1⟩ | ⟨h0, h1⟩
    · have := pathPos_inj P (a := n) (b := i) (by omega) (by omega) (position2_ext h0 heq)
      omega
    · have := pathPos_inj P (a := n + 1) (b := i) (by omega) (by omega)
        (position2_ext h1 (by omega))
      omega
  · refine h.clear n (by omega) hn2 _ ?_ hmid
    rw [onOpenRay_north_iff]
    simp only [shieldBase, glueMid, scale4Midpoint]
    constructor
    · show _ = _ + _
      omega
    · show _ + _ < _
      omega

/-- **Row 30, strip (west side).** `x_i + 1 ≤ x_n` for `i + 1 ≤ n ≤ j`. -/
theorem IsShield.strip_lo (h : IsShield S P i j j) :
    ∀ n, i + 1 ≤ n → n ≤ j → pathPos P i 0 + 1 ≤ pathPos P n 0 := by
  have hk := h.lt_len
  obtain ⟨-, hxi, -⟩ := (gluePoints_east_iff P i).mp h.east_i
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => intro _; omega
  | succ n hn ih =>
    intro hnj
    have ih' := ih (by omega)
    have hadj := pathPos_adjacent P (a := n) (by omega)
    by_contra hlt
    apply h.no_cross_i hn (by omega)
    rcases adjacent_coords hadj with ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ <;> omega

/-- **Row 30, strip (east side).** `x_n ≤ x_j` for `n ≤ j`. -/
theorem IsShield.strip_hi (h : IsShield S P i j j) : ∀ n ≤ j, pathPos P n 0 ≤ pathPos P j 0 := by
  have hk := h.lt_len
  have hij := h.lt_ij
  obtain ⟨-, hxj, hyj⟩ := (gluePoints_east_iff P j).mp h.east_j
  have key : ∀ d, d ≤ j → pathPos P (j - d) 0 ≤ pathPos P j 0 := by
    intro d
    induction d with
    | zero => intro _; simp
    | succ d ih =>
      intro hd
      have ih' := ih (by omega)
      have e : j - (d + 1) + 1 = j - d := by omega
      have hadj := pathPos_adjacent P (a := j - (d + 1)) (by omega)
      rw [e] at hadj
      by_contra hgt
      have hrow : pathPos P (j - d) 1 = pathPos P (j - (d + 1)) 1 := by
        rcases adjacent_coords hadj with ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ <;> omega
      have hmem : (pathPos P (j - (d + 1)), pathPos P (j - d)) ∈ obstacles S P := by
        have := pathObstacles_subset S P (bond_mem P (a := j - (d + 1)) (by omega))
        rw [e] at this; exact this
      have hy := h.no_cross_j hmem (by
        rcases adjacent_coords hadj with ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ <;> omega)
        hrow
      have := pathPos_inj P (a := j - (d + 1)) (b := j + 1) (by omega) (by omega)
        (position2_ext (by
          rcases adjacent_coords hadj with ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ <;> omega)
          (by omega))
      omega
  intro n hn
  have := key (j - n) (by omega)
  rwa [show j - (j - n) = n by omega] at this

/-- **Row 30, seed side.** Every seed tile has `x ≤ x_j`: the anchor segment and the seed–seed
segments do not cross the glue column of `j`. -/
theorem IsShield.seed_le (h : IsShield S P i j j) {parent : Node 2 (GluePort Label)}
    (hP : SeedAnchored S parent P) : ∀ x ∈ S.seed.support, x 0 ≤ pathPos P j 0 := by
  have hk := h.lt_len
  have hij := h.lt_ij
  obtain ⟨-, hxj, hyj⟩ := (gluePoints_east_iff P j).mp h.east_j
  have vac : ∀ n, n < P.nodes.length → pathPos P n ∉ S.seed.support := by
    intro n hn hs
    have hmem : pathNode P n ∈ P.nodes := by
      rw [pathNode_eq_getElem P hn]; exact List.getElem_mem hn
    exact hs (hP.vacant _ hmem)
  have hpar : parent.1 ∈ S.seed.support := by
    have h1 : S.seed parent.1 = some parent.2 := hP.parent_occupied
    show S.seed parent.1 ≠ none
    rw [h1]; exact Option.some_ne_none _
  have hadjPar : Adjacent (pathPos P 0) parent.1 := by
    obtain ⟨dir, hdir, -⟩ := hP.parent_step
    rw [pathPos_zero]; exact ⟨dir, hdir.symm⟩
  have hP0 := h.strip_hi 0 (Nat.zero_le _)
  have parLe : parent.1 0 ≤ pathPos P j 0 := by
    by_contra hgt
    have hrow : parent.1 1 = pathPos P 0 1 := by
      rcases adjacent_coords hadjPar with ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ <;> omega
    have hy := h.no_cross_j (A := pathPos P 0) (B := parent.1)
      (Or.inr ⟨pathPos_zero P, hadjPar, hpar⟩)
      (by rcases adjacent_coords hadjPar with ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ <;> omega)
      hrow
    have := pathPos_inj P (a := 0) (b := j) (by omega) (by omega)
      (position2_ext (by
        rcases adjacent_coords hadjPar with ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ <;> omega) hy)
    omega
  have chain : ∀ x, Relation.ReflTransGen (RestrictedEdge Adjacent S.seed.support) parent.1 x →
      x 0 ≤ pathPos P j 0 := by
    intro x hr
    induction hr with
    | refl => exact parLe
    | @tail b c _ hbc ih =>
      obtain ⟨hb1, hc1, hadj⟩ := hbc
      by_contra hgt
      have hrow : (b 0 = pathPos P j 0 ∧ c 0 = pathPos P j 0 + 1) ∧ c 1 = b 1 := by
        rcases adjacent_coords hadj with ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ <;> omega
      have hy := h.no_cross_j (A := b) (B := c) (Or.inl (Or.inr ⟨hadj, hb1, hc1⟩))
        (Or.inl hrow.1) hrow.2
      have e : b = pathPos P j := position2_ext hrow.1.1 hy
      exact vac j (by omega) (by rw [← e]; exact hb1)
  exact fun x hx => chain x (S.seed_isAssembly.connected hpar hx)

/-- **Row 30 — Claim 3.11** (mrw. 1261–1280, repaired per S02/X12).  At temperature one, a
seed-anchored path with a shield `(i, j, k)` such that `j = k` pumps at the specified pair
`(i, j)` (pumping vector `P_iP_j`). -/
theorem IsShield.claim311 (htemperature : S.TemperatureOne) {parent : Node 2 (GluePort Label)}
    (hP : SeedAnchored S parent P) {k : ℕ} (h : IsShield S P i j k) (hjk : j = k) :
    ∃ hij : i < j, ∃ hj : j < P.nodes.length, PumpsAt S P i j hij hj := by
  subst hjk
  have hij := h.lt_ij
  have hk := h.lt_len
  have hj : j < P.nodes.length := by omega
  have hv := h.vector_east
  obtain ⟨-, hxi, hyi⟩ := (gluePoints_east_iff P i).mp h.east_i
  have hlo := h.strip_lo
  have hhi := h.strip_hi
  have hseed := h.seed_le hP
  refine ⟨hij, hj, ?_⟩
  have hei : Position.translate west.step (P.nodes[i + 1]'(by omega)).1 =
      (P.nodes[i]'(by omega)).1 := by
    rw [← pathPos_eq_getElem P (n := i + 1) (by omega), ← pathPos_eq_getElem P (n := i) (by omega)]
    apply position2_ext
    · simp [west, Direction.step, AxisSign.coefficient, Position.translate]; omega
    · simp [west, Direction.step, AxisSign.coefficient, Position.translate]; omega
  have hlab : (P.nodes[j]'hj).2 west.opposite = (P.nodes[i]'(by omega)).2 west.opposite := by
    have e := h.same_glue
    rw [pathNode_eq_getElem P (n := i) (by omega), pathNode_eq_getElem P hj] at e
    exact e.symm
  have blockLo : ∀ c x, x ∈ P.pumpBlock i j hij hj c →
      pathPos P i 0 + 1 + c * (pathPos P j 0 - pathPos P i 0) ≤ x 0 ∧
        x 0 ≤ pathPos P i 0 + (c + 1) * (pathPos P j 0 - pathPos P i 0) := by
    intro c x hx
    obtain ⟨ρ, hρ, e⟩ := pumpBlock_x P hij hj hx
    have l1 := hlo (i + 1 + ρ) (by omega) (by omega)
    have u1 := hhi (i + 1 + ρ) (by omega)
    constructor <;> nlinarith
  obtain ⟨R, hR, hanch, -⟩ := P.pumpCertificate_ray S htemperature hP i j hij hj west hei hlab
    (fun c c' hcc => by
      rw [Set.disjoint_left]
      intro x hx hx'
      have b1 := blockLo c x hx
      have b2 := blockLo c' x hx'
      have hc : (c : ℤ) + 1 ≤ c' := by exact_mod_cast hcc
      have := mul_le_mul_of_nonneg_right hc (show (0 : ℤ) ≤ pathPos P j 0 - pathPos P i 0 by omega)
      nlinarith)
    (fun c hc => by
      rw [Set.disjoint_left]
      intro x hx hxs
      have b1 := blockLo c x hx
      have hs := hseed x hxs
      have hc' : (1 : ℤ) ≤ c := by exact_mod_cast hc
      have := mul_le_mul_of_nonneg_right hc' (show (0 : ℤ) ≤ pathPos P j 0 - pathPos P i 0 by omega)
      nlinarith)
    (fun c hc => by
      rw [Set.disjoint_left]
      intro x hx ⟨n, hn, hnx⟩
      have b1 := blockLo c x hx
      rw [P.pumpWord_of_le i j hij hj hn, ← pathPos_eq_getElem P (by omega)] at hnx
      have hs := hhi n (by omega)
      rw [hnx] at hs
      have hc' : (1 : ℤ) ≤ c := by exact_mod_cast hc
      have := mul_le_mul_of_nonneg_right hc' (show (0 : ℤ) ≤ pathPos P j 0 - pathPos P i 0 by omega)
      nlinarith)
  exact ⟨parent, R, hR, hanch⟩

end JK

end MRW20

end Tile



end

-- source: Tile.MRW20.Route.Contacts
section

namespace Tile

namespace MRW20

namespace Route

open Geometry Geometry.Planar ATAM ATAM.Paths

variable {Label : Type*} [DecidableEq Label]

section Lists

end Lists

section Forward

variable {S : System 2 Label} {P : TypedPath 2 S.glue.interactionLaw} {i j k : ℕ}
  {h : IsShield S P i j k} {W : LatticePath 2}

/-- No inversion: strong induction on the later index `e`; an inversion whose `e` is minimal
contradicts `inversion_false` (P3 §4: "assume `e` minimal"). -/
theorem no_inversion (hW : ContactWalk h W) : ∀ e : ℕ, ∀ {a b d : ℕ}, a < b →
    b < W.vertices.length → d ≤ k → i + 1 ≤ e → W.vertexAt a = pathPos P d →
    W.vertexAt b = pathPos P e → ¬e < d := by
  intro e
  induction e using Nat.strong_induction_on with
  | _ e ih =>
    intro a b d hab hb hdk he hda heb hed
    by_cases hmin : ∀ g, a < g → g < W.vertices.length → ∀ f, i + 1 ≤ f → f < e →
        W.vertexAt g ≠ pathPos P f
    · exact inversion_false hW ⟨hab, hb, hed, hdk, he, hda, heb, hmin⟩
    · push Not at hmin
      obtain ⟨g, hag, hg, f, hf1, hfe, hgf⟩ := hmin
      exact ih f hfe hag hg hdk hf1 hda hgf (lt_trans hfe hed)

/-- **Claim 3.10 for a `ContactWalk`.** -/
theorem forward_of_contactWalk (hW : ContactWalk h W) {a b d e : ℕ} (hab : a < b)
    (hb : b < W.vertices.length) (hdk : d ≤ k) (he : i + 1 ≤ e)
    (hda : W.vertexAt a = pathPos P d) (heb : W.vertexAt b = pathPos P e) : d < e := by
  rcases lt_trichotomy d e with h1 | h1 | h1
  · exact h1
  · subst h1
    have := W.vertexAt_inj (by omega) hb (hda.trans heb.symm)
    omega
  · exact absurd h1 (no_inversion hW e hab hb hdk he hda heb)

end Forward

section Adm

variable {S : System 2 Label} {P : TypedPath 2 S.glue.interactionLaw} {i j k : ℕ}
  {h : IsShield S P i j k} {q : List (Position 2)}

end Adm

section Claim

variable {S : System 2 Label} {P : TypedPath 2 S.glue.interactionLaw} {i j k : ℕ}

/-- **Row 29 — Claim 3.10** (mrw. 1157–1257), repaired form (PLAN v10 row 29, proof P3):
for **every** admissible route `q` (the paper's `S`, `Admissible`) and its DEG-normalised route
`r̂ = normalize (q_{1..})` (row 28a), if `r̂_a = pos(P_d)` and `r̂_b = pos(P_e)` with `a < b` and
`d, e ∈ {i+1, …, k}`, then `d < e`.  No selector or maximality is used. -/
theorem claim_3_10 (h : IsShield S P i j k) {q : List (Position 2)} (hq : Admissible h q)
    {a b d e : ℕ} (hab : a < b) (hb : b < (normalize P i j k q.tail).length)
    (hd : i + 1 ≤ d ∧ d ≤ k) (he : i + 1 ≤ e ∧ e ≤ k)
    (ha' : (normalize P i j k q.tail)[a] = pathPos P d)
    (hb' : (normalize P i j k q.tail)[b] = pathPos P e) : d < e :=
  forward_of_contactWalk (routePath_contact hq) hab hb hd.2 he.1
    ((routePath_vertexAt hq (by omega)).trans ha') ((routePath_vertexAt hq hb).trans hb')

/-- **Row 29 — Claim 3.10 for `r̂ = cutRoute h`**, the normalised `≻_H`-selected route. -/
theorem claim_3_10_cutRoute (h : IsShield S P i j k) {a b d e : ℕ} (hab : a < b)
    (hb : b < (cutRoute h).length) (hd : i + 1 ≤ d ∧ d ≤ k) (he : i + 1 ≤ e ∧ e ≤ k)
    (ha' : (cutRoute h)[a] = pathPos P d) (hb' : (cutRoute h)[b] = pathPos P e) : d < e :=
  claim_3_10 h (qStar_admissible h) hab hb hd he ha' hb'

end Claim

end Route

end MRW20

end Tile



end

-- source: Tile.MRW20.RegionD
section

namespace Tile

namespace MRW20

open Geometry Geometry.Planar ATAM ATAM.Paths

variable {Label : Type*} [DecidableEq Label]

section RegionD

variable {S : System 2 Label} {P : TypedPath 2 S.glue.interactionLaw} {i j k : ℕ}

theorem IsShield.cutD_m (h : IsShield S P i j k) : h.cutD.m = 4 * (k - j) := glueCut_m

/-- The core of `d` is the slice of the core of `c` after glue `j`. -/
theorem IsShield.cutD_core (h : IsShield S P i j k) {t : ℕ} (ht : t ≤ 4 * (k - j)) :
    h.cutD.core.pt t = h.cut.core.pt (t + 4 * (j - i)) := by
  have hij := h.lt_ij
  have hjk := h.le_jk
  show (glueCore (positionPath P) h.le_jk h.len_pos).pt t =
    (glueCore (positionPath P) h.lt_ik.le h.len_pos).pt (t + 4 * (j - i))
  rw [glueCore_pt _ _ _ ht, glueCore_pt _ _ _ (by omega)]
  congr 1
  omega

/-- From its core on, the chain of `d` is the chain of `c` shifted by `4(j − i)`. -/
theorem IsShield.cutD_cutPt (h : IsShield S P i j k) {t : ℤ} (ht : 0 ≤ t) :
    h.cutD.cutPt t = h.cut.cutPt (t + 4 * ((j : ℤ) - i)) := by
  have hij := h.lt_ij
  have hjk := h.le_jk
  have hmc := h.cut_m
  have hmd := h.cutD_m
  by_cases htm : t ≤ h.cutD.m
  · rw [h.cutD.cutPt_core ht htm, h.cut.cutPt_core (by omega) (by rw [hmc]; rw [hmd] at htm; omega),
      h.cutD_core (by rw [hmd] at htm; omega)]
    congr 1
    omega
  · rw [h.cutD.cutPt_ray1 (by omega), h.cut.cutPt_ray1 (by rw [hmc]; rw [hmd] at htm; omega)]
    have e1 : h.cutD.core.pt h.cutD.m =
        scale4Midpoint ((positionPath P).vertexAt k) ((positionPath P).vertexAt (k + 1)) :=
      glueCut_end
    have e2 : h.cut.core.pt h.cut.m =
        scale4Midpoint ((positionPath P).vertexAt k) ((positionPath P).vertexAt (k + 1)) :=
      glueCut_end
    unfold TwoEndedCut.X1 TwoEndedCut.y1
    rw [e1, e2]
    have hc1 : h.cutD.d1.coefficient = 1 := rfl
    have hc2 : h.cut.d1.coefficient = 1 := rfl
    rw [hc1, hc2, hmc, hmd]
    refine Prod.ext rfl ?_
    show _ + 1 * (t - ((4 * (k - j) : ℕ) : ℤ)) = _ + 1 * (t + 4 * ((j : ℤ) - i) - ((4 * (k - i) : ℕ) : ℤ))
    push_cast [Nat.cast_sub hjk, Nat.cast_sub h.lt_ik.le]
    ring

/-- **Row 31a — `D ⊆ C`** (mrw. 1296–1297; G1.11 nesting, mixed tails).  The closed region
`D` (right shore of `d`) is contained in the workspace `C` (right shore of `c`). -/
theorem IsShield.regionD_subset (h : IsShield S P i j k) : h.regionD ⊆ h.workspace := by
  have hk := h.lt_len
  have hij := h.lt_ij
  have hjk := h.le_jk
  have hv := h.vector_east
  obtain ⟨-, hxj, hyj⟩ := (gluePoints_east_iff P j).mp h.east_j
  have VP : ∀ n, n < P.nodes.length → (positionPath P).vertexAt n = pathPos P n :=
    fun n hn => positionPath_vertexAt P hn
  have hmidj : h.cutD.core.pt 0 = (4 * pathPos P j 0 + 2, 4 * pathPos P j 1) := by
    have e : h.cutD.core.pt 0 =
        scale4Midpoint ((positionPath P).vertexAt j) ((positionPath P).vertexAt (j + 1)) :=
      glueCut_start
    rw [e, VP j (by omega), VP (j + 1) (by omega)]
    simp only [scale4Midpoint, hxj, hyj, Prod.mk.injEq]
    constructor <;> ring
  -- the south tail of `d` avoids `c`
  have offRay : ∀ y : ℤ, y < 4 * pathPos P j 1 →
      ¬h.cut.OnCut (4 * pathPos P j 0 + 2, y) := by
    intro y hy hon
    rcases glueCut_onCut hon with ⟨t, h1, h2, he⟩ | hr0 | hr1
    · obtain ⟨s, hs, hhit⟩ := microWalk_hits (positionPath P)
        (by rw [positionPath_length]; omega) (t := t) (by rw [positionPath_length]; omega)
      rw [he] at hhit
      exact h.vis_j.2 s (pathObstacles_subset S P hs) _ ((onOpenRay_south_iff _ _).mpr
        ⟨by simp only [scale4Midpoint]; omega, by simp only [scale4Midpoint]; omega⟩) hhit
    · rw [onOpenRay_vert_iff, VP i (by omega), VP (i + 1) (by omega)] at hr0
      obtain ⟨-, hxi, -⟩ := (gluePoints_east_iff P i).mp h.east_i
      have := hr0.1
      simp only [scale4Midpoint] at this
      omega
    · rw [onOpenRay_vert_iff, VP k (by omega), VP (k + 1) hk] at hr1
      have hc : AxisSign.positive.coefficient = 1 := rfl
      rw [hc] at hr1
      obtain ⟨hx1, hx2⟩ := hr1
      simp only [scale4Midpoint] at hx1 hx2
      exact h.vis_j.2 _ (pathObstacles_subset S P (bond_mem P hk)) _
        ((onOpenRay_south_iff _ _).mpr ⟨by simp only [scale4Midpoint]; omega,
          by simp only [scale4Midpoint]; omega⟩) (hits_mid (pathPos_adjacent P hk))
  have rightRay : ∀ y : ℤ, y < 4 * pathPos P j 1 →
      h.cut.StrictRight (4 * pathPos P j 0 + 2, y) := by
    intro y hy
    exact south_strictRight h.cut rfl rfl (by rw [h.cut_X0]; dsimp only; omega)
      (fun r => offRay _ (by dsimp only; omega))
  -- every cut edge of `d` is a right edge of `c`
  have hcurve : h.cut.CurveInClosedRight h.cutD := by
    rintro e ⟨t, he⟩
    by_cases ht : 0 ≤ t
    · left
      refine ⟨t + 4 * ((j : ℤ) - i), ?_⟩
      rw [← h.cutD_cutPt ht, show t + 4 * ((j : ℤ) - i) + 1 = (t + 1) + 4 * ((j : ℤ) - i) by ring,
        ← h.cutD_cutPt (by omega)]
      exact he
    · right
      have hq : h.cutD.cutPt t = (4 * pathPos P j 0 + 2, 4 * pathPos P j 1 + t) := by
        rw [h.cutD.cutPt_ray0 (by omega)]
        unfold TwoEndedCut.X0 TwoEndedCut.y0
        rw [hmidj]
        have hd : h.cutD.d0.coefficient = -1 := rfl
        rw [hd]
        refine Prod.ext rfl ?_
        show 4 * pathPos P j 1 + -1 * -t = 4 * pathPos P j 1 + t
        ring
      have hR := rightRay (4 * pathPos P j 1 + t) (by omega)
      have hswap : e.Traverses (h.cutD.cutPt (t + 1)) (h.cutD.cutPt t) := by
        rcases he with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inr ⟨h2, h1⟩
        · exact Or.inl ⟨h2, h1⟩
      rw [hq] at hswap
      obtain ⟨f1, f2, -⟩ := h.cut.flank_parity_of_offcut hswap hR.1
      exact ⟨by unfold TwoEndedCut.RightCell; rw [f1]; exact hR.2,
        by unfold TwoEndedCut.RightCell; rw [f2]; exact hR.2⟩
  -- a cell left of both cuts
  obtain ⟨B, hB⟩ : ∃ B : ℤ, ∀ t ≤ h.cut.m, B ≤ (h.cut.core.pt t).1 := by
    refine ⟨-(∑ t ∈ Finset.range (h.cut.m + 1), |(h.cut.core.pt t).1|), fun t ht => ?_⟩
    have h1 : |(h.cut.core.pt t).1| ≤ ∑ t ∈ Finset.range (h.cut.m + 1), |(h.cut.core.pt t).1| :=
      Finset.single_le_sum (f := fun t => |(h.cut.core.pt t).1|) (fun _ _ => abs_nonneg _)
        (Finset.mem_range.mpr (by omega))
    have h2 := neg_abs_le (h.cut.core.pt t).1
    linarith
  have hwc : h.cut.LeftCell (B - 1, 0) :=
    (h.cut.g1_7.2.2.2.2.2.2.2 ⟨rfl, rfl⟩).1 _ (fun t ht => by have := hB t ht; dsimp only; omega)
  have hwd : h.cutD.LeftCell (B - 1, 0) := by
    refine (h.cutD.g1_7.2.2.2.2.2.2.2 ⟨rfl, rfl⟩).1 _ (fun t ht => ?_)
    have ht' : t ≤ 4 * (k - j) := by rw [h.cutD_m] at ht; exact ht
    rw [h.cutD_core ht']
    have := hB (t + 4 * (j - i)) (by rw [h.cut_m]; omega)
    dsimp only
    omega
  have hmix : h.cut.d0 ≠ h.cut.d1 := by show AxisSign.negative ≠ AxisSign.positive; decide
  have hmixd : h.cutD.d0 ≠ h.cutD.d1 := by show AxisSign.negative ≠ AxisSign.positive; decide
  exact fun p hp => (h.cut.g1_11 h.cutD hmix hmixd hcurve _ hwc hwd).2.2.1 p hp

end RegionD

end MRW20

end Tile



end

-- source: Tile.MRW20.RouteRegion
section

namespace Tile

namespace MRW20

namespace Route

open Geometry Geometry.Planar ATAM ATAM.Paths

variable {Label : Type*} [DecidableEq Label]

section Vectors

variable {law : Model.InteractionLaw (GluePort Label)} (P : TypedPath 2 law) (i j : ℕ)

variable {P i j}

theorem fwd_back (x : Position 2) :
    Position.translate (fwdShift P i j) (Position.translate (backShift P i j) x) = x := by
  unfold Position.translate fwdShift backShift
  funext c; simp only [Pi.add_apply, Pi.sub_apply]; omega

theorem back_fwd (x : Position 2) :
    Position.translate (backShift P i j) (Position.translate (fwdShift P i j) x) = x := by
  unfold Position.translate fwdShift backShift
  funext c; simp only [Pi.add_apply, Pi.sub_apply]; omega

theorem translate_back_eq_iff {x y : Position 2} :
    Position.translate (backShift P i j) x = y ↔ x = Position.translate (fwdShift P i j) y := by
  constructor
  · rintro rfl; rw [fwd_back]
  · rintro rfl; rw [back_fwd]

end Vectors

section Embedded

theorem EmbeddedInClosedRight.vertex {κ : TwoEndedCut} {r : List (Position 2)}
    (h : EmbeddedInClosedRight κ r) {y : Position 2} (hy : y ∈ r) :
    κ.ClosedRight (scale4Position y) :=
  h.pts _ (Or.inl ⟨y, hy, rfl⟩)

end Embedded

section Claim313

variable {S : System 2 Label} {P : TypedPath 2 S.glue.interactionLaw} {i j k : ℕ}

/-- **Row 33, consumed form.**  Every translated vertex `r̂_s + P_iP_j` is in `D`. -/
theorem TranslatedRouteInD.vertex {h : IsShield S P i j k} (h33 : TranslatedRouteInD h)
    {y : Position 2} (hy : y ∈ cutRoute h) :
    h.cutD.ClosedRight (scale4Position (Position.translate (fwdShift P i j) y)) :=
  EmbeddedInClosedRight.vertex h33 (List.mem_map_of_mem hy)

/-- `pos(P_{i+1}) + P_iP_j = pos(P_{j+1})`: glues `i` and `j` both point east. -/
theorem _root_.Tile.MRW20.IsShield.fwd_succ (h : IsShield S P i j k) :
    Position.translate (fwdShift P i j) (pathPos P (i + 1)) = pathPos P (j + 1) := by
  have hi := h.east_i.2
  have hj := h.east_j.2
  unfold fwdShift
  rw [hi, hj]
  unfold Position.translate
  funext c; simp only [Pi.add_apply, Pi.sub_apply]; omega

/-- The first vertex of `r̂ + P_iP_j` is `pos(P_{j+1})`. -/
theorem fwd_head (h : IsShield S P i j k) :
    ∃ rest, translatedRoute P i j (cutRoute h) = pathPos P (j + 1) :: rest := by
  obtain ⟨rest, hr⟩ := cutRoute_head h
  refine ⟨rest.map (Position.translate (fwdShift P i j)), ?_⟩
  rw [translatedRoute, hr, List.map_cons, h.fwd_succ]

end Claim313

end Route

end MRW20

end Tile



end

-- source: Tile.MRW20.ShieldInduction
section

namespace Tile

namespace MRW20

open Geometry Geometry.Planar ATAM ATAM.Paths

variable {Label : Type*} [DecidableEq Label]

section Carriers

variable {law : Model.InteractionLaw (GluePort Label)}

end Carriers

section States

variable {S : System 2 Label} {P : TypedPath 2 S.glue.interactionLaw} {i j k : ℕ}

end States

section Init

variable {S : System 2 Label} {P : TypedPath 2 S.glue.interactionLaw} {i j k m₀ : ℕ}

theorem shiftPt_zero (P : TypedPath 2 S.glue.interactionLaw) (i j : ℕ) :
    shiftPt P i j 0 = (0, 0) := by
  simp [shiftPt]

/-- **Row 36b, H1–H3 for `f₀ = L_{m₀}^←`** (mrw. 1977–1993, `s₀ = 0`).  H1: `f₀` is the
reversed ray followed by the zero-length segment `pos(P_{m₀})`.  H2: by Claim 3.7 `f₀ ⊆ C`,
and off `pos(P_{m₀})` it is strictly right of `c`.  H3: `f₀ + q·P_iP_j` lies on the tile column
`4(x_{m₀} + q·v_x)`, east of `f₀` (`v_x > 0`), and is the ray `L_{m₀} + q·P_iP_j`, which misses
`E[P_{i+1..k}]` (Claim 3.6) and hence `c` (`offCut_column`). -/
theorem IsShield.initial_partialState (h : IsShield S P i j k) (hm : IsDominant P i j k m₀) :
    PartialState h m₀ m₀ 0 0 (initialCurve P m₀) := by
  have hk := h.lt_len
  have hlo := hm.eligible.lo
  have hhi := hm.eligible.hi
  have hv := h.vector_east
  refine ⟨⟨le_rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro z _
    right; right; left
    refine ⟨rfl, ?_⟩
    simp only [initialCurve]
    ring
  · intro z z' _ _ e
    have := (Prod.ext_iff.mp e).2
    simp only [initialCurve] at this
    omega
  · simp [initialCurve, scale4Position]
  · intro n
    rw [Nat.cast_zero, shiftPt_zero]
    simp only [initialCurve, domRayPt, Prod.mk_add_mk, add_zero]
    refine Prod.ext rfl ?_
    dsimp only
    ring
  · refine ⟨1, fun _ => 0, fun _ => m₀, fun _ => m₀, fun _ => 0, fun _ => false, rfl, rfl, ?_⟩
    intro l _
    refine ⟨hlo, le_rfl, hhi, by simp, ?_⟩
    intro n hn
    have hn0 : n = 0 := by omega
    subst hn0
    dsimp only
    rw [Nat.cast_zero, shiftPt_zero]
    simp only [Bool.false_eq_true, ↓reduceIte, add_zero, Nat.cast_zero, Prod.mk_add_mk]
    rw [embPt_tile P (by omega)]
    simp [initialCurve, scale4Position]
  · exact hlo
  · exact hhi
  · intro z hz
    rcases eq_or_lt_of_le hz with rfl | hz
    · have hon : h.cut.OnCut (initialCurve P m₀ 0) := by
        have := h.onCut_segPt (n := m₀) (t := 0) (by omega) hhi (by omega) (by omega)
          (fun _ => by omega)
        rw [segPt_zero] at this
        simpa [initialCurve, scale4Position] using this
      exact ⟨Or.inl hon, iff_of_true hon rfl⟩
    · have hray : initialCurve P m₀ z ∈ domRay P m₀ :=
        ⟨rfl, by simp only [initialCurve]; omega⟩
      have hne : initialCurve P m₀ z ≠ scale4Position (pathPos P m₀) := by
        intro e
        have := (Prod.ext_iff.mp e).2
        simp only [initialCurve, scale4Position] at this
        omega
      have hR := (h.claim37 hm).2 _ hray hne
      exact ⟨Or.inr hR, iff_of_false hR.1 (by omega)⟩
  · intro q hq
    have hqv : 0 < (q : ℤ) * (pathPos P j 0 - pathPos P i 0) :=
      mul_pos (by exact_mod_cast hq) (by omega)
    refine ⟨?_, ?_⟩
    · intro z z' _ _ e
      have := (Prod.ext_iff.mp e).1
      simp only [initialCurve, shiftPt, Prod.fst_add] at this
      omega
    · intro z hz
      refine h.offCut_column (c := pathPos P m₀ 0 + q * (pathPos P j 0 - pathPos P i 0))
        (by simp only [initialCurve, shiftPt, Prod.fst_add]; ring) ?_
      intro t h1 h2 e
      refine (h.claim36 hm).2 q (by omega) t h1 h2 ?_
      rw [e]
      simp only [domRayShift, initialCurve, shiftPt, Prod.fst_add, Prod.snd_add,
        Set.mem_ofPred_eq]
      constructor
      · ring
      · nlinarith

end Init

section Extremal

variable {S : System 2 Label} {P : TypedPath 2 S.glue.interactionLaw} {i j k : ℕ}

/-- **Row 36e** (mrw. 2099–2101; v10 sign-off P10-3 §3.1).  For an H4 state the contact set
is nonempty (`(u, 1, v)`) and finite (one exponent `t` per target since `x(P_iP_j) > 0`,
row 14a), so it has a lexicographically largest pair `(a, t)`.  No confinement is bundled. -/
theorem IsShield.exists_extremal_contact (h : IsShield S P i j k) {u m v : ℕ}
    {f : ℤ → Point} (hc : StateContact h u m v f) :
    ∃ a t m', ExtremalContact P i j k u m a t m' := by
  classical
  have hv := h.vector_east
  have hum := hc.um
  have hmv := hc.mv
  have hvk := hc.hi
  set B : ℕ := 2 * ∑ n ∈ Finset.range (k + 1), (pathPos P n 0).natAbs with hB
  have habs : ∀ n ≤ k, ((pathPos P n 0).natAbs : ℤ) ≤ ∑ n ∈ Finset.range (k + 1),
      ((pathPos P n 0).natAbs : ℤ) := fun n hn =>
    Finset.single_le_sum (f := fun n => ((pathPos P n 0).natAbs : ℤ)) (fun _ _ => by positivity)
      (Finset.mem_range.mpr (by omega))
  -- every candidate exponent is bounded by `B`
  have hbound : ∀ a t q, ContactCandidate P i j k u m a t q → t ≤ B := by
    rintro a t q ⟨-, ham, ht, -, hq, e⟩
    have e0 := congrFun e 0
    simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul] at e0
    have h1 : (t : ℤ) ≤ t * (pathPos P j 0 - pathPos P i 0) := by
      have : (1 : ℤ) ≤ pathPos P j 0 - pathPos P i 0 := by omega
      nlinarith
    have ha := habs a (by omega)
    have hq' := habs q hq
    have hsum : (B : ℤ) = 2 * ∑ n ∈ Finset.range (k + 1), ((pathPos P n 0).natAbs : ℤ) := by
      rw [hB]; push_cast; rfl
    have hx1 : pathPos P q 0 ≤ ((pathPos P q 0).natAbs : ℤ) := Int.le_natAbs
    have hx2 : -pathPos P a 0 ≤ ((pathPos P a 0).natAbs : ℤ) := by
      rw [← Int.natAbs_neg]; exact Int.le_natAbs
    have : (t : ℤ) ≤ B := by linarith
    exact_mod_cast this
  let F : Finset (ℕ × ℕ) := ((Finset.range (m + 1)) ×ˢ (Finset.range (B + 1))).filter
    (fun p => ∃ q ∈ Finset.range (k + 1), ContactCandidate P i j k u m p.1 p.2 q)
  have hmemF : ∀ a t q, ContactCandidate P i j k u m a t q → (a, t) ∈ F := by
    intro a t q hcand
    have := hbound a t q hcand
    simp only [F, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
    exact ⟨⟨by have := hcand.2.1; omega, by omega⟩, q, by have := hcand.2.2.2.2.1; omega, hcand⟩
  have hu1 : ContactCandidate P i j k u m u 1 v := by
    refine ⟨le_rfl, hum, le_rfl, by have := hc.lo; omega, hvk, ?_⟩
    rw [Nat.cast_one, one_smul, ← hc.shift]
    funext x
    simp only [Pi.add_apply, Pi.sub_apply]
    omega
  obtain ⟨⟨a, t⟩, hF, hmax⟩ := F.exists_max_image (fun p => p.1 * (B + 1) + p.2)
    ⟨_, hmemF _ _ _ hu1⟩
  simp only [F, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hF
  obtain ⟨⟨-, htB⟩, q, -, hq⟩ := hF
  refine ⟨a, t, q, hq, ?_⟩
  intro a' t' q' hcand
  have hle := hmax _ (hmemF _ _ _ hcand)
  have ht'B := hbound _ _ _ hcand
  dsimp only at hle
  rcases lt_trichotomy a' a with hlt | heq | hgt
  · exact Or.inl hlt
  · subst heq
    exact Or.inr ⟨rfl, by omega⟩
  · exfalso
    have : (a + 1) * (B + 1) ≤ a' * (B + 1) := Nat.mul_le_mul_right _ hgt
    rw [Nat.add_mul, one_mul] at this
    omega

end Extremal

section Termination

variable {S : System 2 Label} {P : TypedPath 2 S.glue.interactionLaw} {i j k : ℕ}

/-- **Row 36k** (mrw. 2361–2366; X4-1 §8).  A completed continuing macro-transition `m < m'`
into an ordinary state (`m' ≤ v' ≤ k`) strictly decreases the measure `k − m`. -/
theorem macro_measure_decreases (h : IsShield S P i j k) {m₀ m u' m' v' s' : ℕ} {a' : ℤ}
    {f' : ℤ → Point} (hnext : OrdinaryState h m₀ u' m' v' s' a' f') (hinc : m < m') :
    stateMeasure k m' < stateMeasure k m := by
  have := hnext.contact.mv
  have := hnext.contact.hi
  unfold stateMeasure
  omega

/-- **Row 36k / row 36, well-founded recursion** (mrw. 2361–2366).  If every ordinary state
admits a completed macro-transition (rows 36a–36j, `ordinary_state_macro_step`), then from
every ordinary state the recursion on `k − m` ends in a pump with vector `P_iP_j`. -/
theorem IsShield.ordinary_state_termination (h : IsShield S P i j k) {m₀ : ℕ}
    (hstep : ∀ u m v s a f, OrdinaryState h m₀ u m v s a f → MacroTransition h m₀ m)
    {u m v s : ℕ} {a : ℤ} {f : ℤ → Point} (hst : OrdinaryState h m₀ u m v s a f) :
    PumpsWithVector S P i j := by
  suffices H : ∀ n, ∀ u m v s a f, stateMeasure k m = n → OrdinaryState h m₀ u m v s a f →
      PumpsWithVector S P i j from H _ u m v s a f rfl hst
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro u m v s a f hn hst
    rcases hstep u m v s a f hst with hp | ⟨u', m', v', s', a', f', hlt, hst'⟩
    · exact hp
    · exact ih _ (hn ▸ macro_measure_decreases h hst' hlt) u' m' v' s' a' f' rfl hst'

end Termination

end MRW20

end Tile



end

-- source: Tile.MRW20.TwoWay
section

namespace Tile

namespace MRW20

namespace TwoWay

open Geometry Geometry.Planar ATAM ATAM.Paths Route

variable {Label : Type*} [DecidableEq Label]

section Steps

variable {law : Model.InteractionLaw (GluePort Label)}

/-- Consecutive nodes of a typed path carry a positive route step. -/
theorem pathNode_step (P : TypedPath 2 law) {n : ℕ} (hn : n + 1 < P.nodes.length) :
    PositiveRouteStep law (pathNode P n) (pathNode P (n + 1)) := by
  rw [pathNode_eq_getElem P (by omega), pathNode_eq_getElem P hn]
  exact List.isChain_iff_getElem.mp P.chain n hn

/-- A positive route step read backwards (the bond is symmetric). -/
theorem positiveRouteStep_symm {a b : Node 2 (GluePort Label)}
    (hs : PositiveRouteStep law a b) : PositiveRouteStep law b a := by
  obtain ⟨dir, hpos, hstr⟩ := hs
  refine ⟨dir.opposite, ?_, ?_⟩
  · rw [← hpos, Direction.step_opposite]
    unfold Position.translate
    funext c; simp only [Pi.add_apply, Pi.neg_apply]; omega
  · rw [bondStrength_reverse]; exact hstr

/-- **The east seam.**  If glues `a` and `b` both point east with the same east port of `P_a`
and `P_b`, then `P_a` binds the tile type of `P_{b+1}` placed at `pos(P_{a+1})`. -/
theorem east_seam (P : TypedPath 2 law) {a b : ℕ} (ha : GluePoints P a east)
    (hb : GluePoints P b east) (hglue : (pathNode P a).2 east = (pathNode P b).2 east) :
    PositiveRouteStep law (pathNode P a) (pathPos P (a + 1), (pathNode P (b + 1)).2) := by
  obtain ⟨dir, hpos, hstr⟩ := pathNode_step P hb.1
  have e2 : (west : Direction 2).step = -(east : Direction 2).step := by
    rw [show (west : Direction 2) = east.opposite from rfl, Direction.step_opposite]
  have hdir : dir = west := by
    apply Direction.step_injective
    have h1 : dir.step + pathPos P (b + 1) = pathPos P b := hpos
    rw [hb.2] at h1
    unfold Position.translate at h1
    rw [e2]
    funext c
    have := congrFun h1 c
    simp only [Pi.add_apply, Pi.neg_apply] at this ⊢
    omega
  subst hdir
  refine ⟨west, ?_, ?_⟩
  · show west.step + pathPos P (a + 1) = pathPos P a
    rw [ha.2]
    unfold Position.translate
    rw [e2]
    funext c; simp only [Pi.add_apply, Pi.neg_apply]; omega
  · have hs : 0 < law.strength ((pathNode P (b + 1)).2 west) ((pathNode P b).2 east) := hstr
    show 0 < law.strength ((pathNode P (b + 1)).2 west) ((pathNode P a).2 east)
    rw [hglue]; exact hs

end Steps

section Grow

variable {S : System 2 Label} {P : TypedPath 2 S.glue.interactionLaw}

theorem take_succ_nodes {a : ℕ} (ha : a < P.nodes.length) :
    P.nodes.take (a + 1) = P.nodes.take a ++ [pathNode P a] := by
  rw [pathNode_eq_getElem P ha]
  exact List.take_succ_eq_append_getElem ha

theorem mem_take_nodes {a : ℕ} {n : Node 2 (GluePort Label)} (hn : n ∈ P.nodes.take (a + 1)) :
    ∃ m ≤ a, m < P.nodes.length ∧ n = pathNode P m := by
  obtain ⟨m, hm, rfl⟩ := List.mem_iff_getElem.mp hn
  rw [List.length_take] at hm
  refine ⟨m, by omega, by omega, ?_⟩
  rw [List.getElem_take, pathNode_eq_getElem P (by omega)]

/-- **Growth after a prefix.**  A simple positive word `Q` that binds to `P_a`, uses inventory
tiles, avoids the seed and avoids `P_{0..a}` extends the seed-anchored `P_{0..a}`: the node list
`P_{0..a} Q` is a seed-anchored typed path through the parent of `P`. -/
theorem grow_after {parent : Node 2 (GluePort Label)} (hP : SeedAnchored S parent P) {a : ℕ}
    (ha : a < P.nodes.length) (Q : TypedWord 2 (GluePort Label))
    (hQ : TypedWord.SimplePositive S.glue.interactionLaw Q)
    (hseam : ∀ y ∈ Q.head?, PositiveRouteStep S.glue.interactionLaw (pathNode P a) y)
    (hinv : ∀ n ∈ Q, n.2 ∈ S.tileSet) (hseed : ∀ n ∈ Q, n.1 ∉ S.seed.support)
    (hpre : ∀ n ∈ Q, ∀ m ≤ a, n.1 ≠ pathPos P m) :
    ∃ W : TypedPath 2 S.glue.interactionLaw, SeedAnchored S parent W ∧
      W.nodes = P.nodes.take (a + 1) ++ Q := by
  have htake : P.nodes.take (a + 1) ≠ [] := by
    rw [take_succ_nodes ha]; simp
  have hsimple : TypedWord.SimplePositive S.glue.interactionLaw (P.nodes.take (a + 1) ++ Q) := by
    refine (TypedWord.simplePositive_append _ _).mpr ⟨P.simple.take _, hQ, ?_, ?_⟩
    · intro x hx y hy hxy
      obtain ⟨n, hn, rfl⟩ := TypedWord.mem_positions.mp hx
      obtain ⟨n', hn', rfl⟩ := TypedWord.mem_positions.mp hy
      obtain ⟨m, hm, -, rfl⟩ := mem_take_nodes hn
      exact hpre n' hn' m hm hxy.symm
    · intro x hx y hy
      rw [take_succ_nodes ha, List.getLast?_concat, Option.mem_some_iff] at hx
      subst hx
      exact hseam y hy
  let W : TypedPath 2 S.glue.interactionLaw :=
    ⟨P.nodes.take (a + 1) ++ Q, List.append_ne_nil_of_left_ne_nil htake Q, hsimple⟩
  have hhead : W.head = P.head := by
    rw [TypedPath.head_eq_getElem, TypedPath.head_eq_getElem]
    show (P.nodes.take (a + 1) ++ Q)[0]'_ = _
    rw [List.getElem_append_left (by rw [List.length_take]; have := P.nodes_length_pos; omega),
      List.getElem_take]
  refine ⟨W, ⟨hP.parent_occupied, ?_, ?_, ?_⟩, rfl⟩
  · rw [hhead]; exact hP.parent_step
  · intro n hn
    rcases List.mem_append.mp hn with hn | hn
    · exact hP.inventory n (List.mem_of_mem_take hn)
    · exact hinv n hn
  · intro n hn
    rcases List.mem_append.mp hn with hn | hn
    · exact hP.vacant n (List.mem_of_mem_take hn)
    · have := hseed n hn
      simp only [Configuration.support, Set.mem_ofPred_eq, not_not] at this
      exact this

end Grow

section RouteFacts

variable {S : System 2 Label} {P : TypedPath 2 S.glue.interactionLaw} {i j k : ℕ}

theorem route_facts (h : IsShield S P i j k) :
    (route h).Nodup ∧ (route h).IsChain (GraphEdge P i j k) ∧
      (∀ x ∈ route h, GraphVertex P i j k x ∧ x ≠ pathPos P i) ∧
      ∀ x ∈ route h, h.cut.ClosedRight (scale4Position x) := by
  have hq := qStar_admissible h
  have he := qStar_eq_cons h
  have hnd := hq.nodup
  rw [he, List.nodup_cons] at hnd
  have hch := hq.edges
  rw [he] at hch
  refine ⟨hnd.2, hch.tail, fun x hx => ⟨hq.vertices x (by rw [he]; exact List.mem_cons_of_mem _ hx),
    fun e => hnd.1 (e ▸ hx)⟩, fun x hx => hq.curve _ (Or.inr (Or.inl ⟨x, ?_, rfl⟩))⟩
  rw [he]; exact hx

theorem cutRoute_facts (h : IsShield S P i j k) :
    (cutRoute h).Nodup ∧ (cutRoute h).IsChain (GraphEdge P i j k) ∧
      (∀ x ∈ cutRoute h, GraphVertex P i j k x ∧ x ≠ pathPos P i) ∧
      ∀ x ∈ cutRoute h, h.cut.ClosedRight (scale4Position x) := by
  obtain ⟨t, ht⟩ := cutRoute_prefix h
  obtain ⟨h1, h2, h3, h4⟩ := route_facts h
  rw [← ht] at h1 h2 h3 h4
  exact ⟨(List.nodup_append.mp h1).1, (List.isChain_append.mp h2).1,
    fun x hx => h3 x (List.mem_append_left _ hx), fun x hx => h4 x (List.mem_append_left _ hx)⟩

/-- Edges of `r̂` are original or translated source edges (never the entry edge). -/
theorem edge_cases (h : IsShield S P i j k) {y x : Position 2} (he : GraphEdge P i j k y x)
    (hy : y ≠ pathPos P i) (hx : x ≠ pathPos P i) :
    (∃ n n', i + 1 ≤ n ∧ n ≤ k ∧ i + 1 ≤ n' ∧ n' ≤ k ∧ y = pathPos P n ∧ x = pathPos P n' ∧
        PositiveRouteStep S.glue.interactionLaw (pathNode P n) (pathNode P n')) ∨
      ∃ n n', j + 1 ≤ n ∧ n ≤ k ∧ j + 1 ≤ n' ∧ n' ≤ k ∧
        y = Position.translate (backShift P i j) (pathPos P n) ∧
        x = Position.translate (backShift P i j) (pathPos P n') ∧
        PositiveRouteStep S.glue.interactionLaw (pathNode P n) (pathNode P n') := by
  have hk := h.lt_len
  rcases he with hE | ⟨n, hn1, hn2, hE⟩ | ⟨n, hn1, hn2, hE⟩
  · rcases Sym2.eq_iff.mp hE with ⟨rfl, -⟩ | ⟨-, rfl⟩
    · exact absurd rfl hy
    · exact absurd rfl hx
  · left
    rcases Sym2.eq_iff.mp hE with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨n, n + 1, hn1, by omega, by omega, by omega, rfl, rfl, pathNode_step P (by omega)⟩
    · exact ⟨n + 1, n, by omega, by omega, hn1, by omega, rfl, rfl,
        positiveRouteStep_symm (pathNode_step P (by omega))⟩
  · right
    rcases Sym2.eq_iff.mp hE with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨n, n + 1, hn1, by omega, by omega, by omega, rfl, rfl, pathNode_step P (by omega)⟩
    · exact ⟨n + 1, n, by omega, by omega, hn1, by omega, rfl, rfl,
        positiveRouteStep_symm (pathNode_step P (by omega))⟩

end RouteFacts

section Common

variable {S : System 2 Label}

section Defs

variable (P : TypedPath 2 S.glue.interactionLaw) (i j k : ℕ)

end Defs

variable {P : TypedPath 2 S.glue.interactionLaw} {i j k : ℕ}

theorem routeTile_agrees (hk : k < P.nodes.length) {x : Position 2}
    (hx : OrigAt P i k x ∨ TransAt P i j k x) (hc : ¬ConflictAt P i j k x) :
    AgreesBoth P i j k (routeNode P i j k x) := by
  classical
  unfold routeNode routeTile
  by_cases ho : OrigAt P i k x
  · rw [dif_pos ho]
    obtain ⟨h1, h2, h3⟩ := ho.choose_spec
    refine ⟨fun a ha1 ha2 ha => ?_, fun b hb1 hb2 hb => ?_⟩
    · have : a = ho.choose := pathPos_inj P (by omega) (by omega) (ha.trans h3.symm)
      rw [this]
    · by_contra hne
      exact hc ⟨_, b, h1, h2, hb1, hb2, h3, hb, fun e => hne e.symm⟩
  · rw [dif_neg ho]
    have ht : TransAt P i j k x := hx.resolve_left ho
    rw [dif_pos ht]
    obtain ⟨h1, h2, h3⟩ := ht.choose_spec
    refine ⟨fun a ha1 ha2 ha => absurd ⟨a, ha1, ha2, ha⟩ ho, fun b hb1 hb2 hb => ?_⟩
    have e : pathPos P b = pathPos P ht.choose :=
      Position.translate_injective _ (hb.trans h3.symm)
    rw [pathPos_inj P (by omega) (by omega) e]

theorem routeTile_mem (x : Position 2) : ∃ n ∈ P.nodes, n.2 = routeTile P i j k x := by
  classical
  unfold routeTile
  have mem : ∀ m, m ≤ k → m < P.nodes.length → pathNode P m ∈ P.nodes := fun m _ hm => by
    rw [pathNode_eq_getElem P hm]; exact List.getElem_mem hm
  by_cases ho : OrigAt P i k x
  · rw [dif_pos ho]
    by_cases hm : ho.choose < P.nodes.length
    · exact ⟨_, mem _ ho.choose_spec.2.1 hm, rfl⟩
    · refine ⟨P.head, ?_, ?_⟩
      · rw [P.head_eq_getElem]; exact List.getElem_mem _
      · unfold pathNode
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega), Option.getD_none]
  · rw [dif_neg ho]
    by_cases ht : TransAt P i j k x
    · rw [dif_pos ht]
      by_cases hm : ht.choose < P.nodes.length
      · exact ⟨_, mem _ ht.choose_spec.2.1 hm, rfl⟩
      · refine ⟨P.head, ?_, ?_⟩
        · rw [P.head_eq_getElem]; exact List.getElem_mem _
        · unfold pathNode
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega), Option.getD_none]
    · rw [dif_neg ht]
      exact ⟨P.head, by rw [P.head_eq_getElem]; exact List.getElem_mem _, rfl⟩

/-- Vertices of `r̂` are positions of one of the two copies. -/
theorem orig_or_trans (h : IsShield S P i j k) {x : Position 2} (hx : x ∈ cutRoute h) :
    OrigAt P i k x ∨ TransAt P i j k x := by
  obtain ⟨hv, hne⟩ := (cutRoute_facts h).2.2.1 x hx
  rcases hv with rfl | ⟨n, h1, h2, rfl⟩ | ⟨n, h1, h2, rfl⟩
  · exact absurd rfl hne
  · exact Or.inl ⟨n, h1, h2, rfl⟩
  · exact Or.inr ⟨n, h1, h2, rfl⟩

/-- Two agreeing nodes on a route edge are bonded. -/
theorem routeBond (h : IsShield S P i j k) {y x : Position 2} (he : GraphEdge P i j k y x)
    (hy : y ∈ cutRoute h) (hx : x ∈ cutRoute h) {ty tx : TileType 2 (GluePort Label)}
    (hay : AgreesBoth P i j k (y, ty)) (hax : AgreesBoth P i j k (x, tx)) :
    PositiveRouteStep S.glue.interactionLaw (y, ty) (x, tx) := by
  rcases edge_cases h he ((cutRoute_facts h).2.2.1 y hy).2 ((cutRoute_facts h).2.2.1 x hx).2 with
    ⟨n, n', h1, h2, h3, h4, rfl, rfl, hs⟩ | ⟨n, n', h1, h2, h3, h4, rfl, rfl, hs⟩
  · have e1 : (pathNode P n).2 = ty := hay.1 n h1 h2 rfl
    have e2 : (pathNode P n').2 = tx := hax.1 n' h3 h4 rfl
    rw [← e1, ← e2]; exact hs
  · have e1 : (pathNode P n).2 = ty := hay.2 n h1 h2 rfl
    have e2 : (pathNode P n').2 = tx := hax.2 n' h3 h4 rfl
    rw [← e1, ← e2]; exact hs.translate _

theorem mem_takeWhile_imp' {α : Type*} {p : α → Bool} :
    ∀ {l : List α} {x : α}, x ∈ l.takeWhile p → p x = true
  | [], x, hx => by simp at hx
  | a :: l, x, hx => by
    simp only [List.takeWhile_cons] at hx
    split at hx
    · rcases List.mem_cons.mp hx with rfl | hx
      · assumption
      · exact mem_takeWhile_imp' hx
    · simp at hx

theorem cleanPrefix_prefix (h : IsShield S P i j k) : cleanPrefix h <+: cutRoute h :=
  List.takeWhile_prefix _

theorem mem_cleanPrefix (h : IsShield S P i j k) {x : Position 2} (hx : x ∈ cleanPrefix h) :
    x ∈ cutRoute h ∧ ¬ConflictAt P i j k x := by
  classical
  refine ⟨(cleanPrefix_prefix h).subset hx, ?_⟩
  have := mem_takeWhile_imp' hx
  simpa using this

theorem positions_commonWord (h : IsShield S P i j k) :
    TypedWord.positions (commonWord h) = cleanPrefix h := by
  simp [TypedWord.positions, commonWord, routeNode, Function.comp_def]

theorem agrees_commonWord (h : IsShield S P i j k) :
    ∀ n ∈ commonWord h, AgreesBoth P i j k n := by
  intro n hn
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hn
  obtain ⟨hx1, hx2⟩ := mem_cleanPrefix h hx
  exact routeTile_agrees (by have := h.lt_len; omega) (orig_or_trans h hx1) hx2

theorem chain_of_mem {α : Type*} {R R' : α → α → Prop} {l : List α} (hc : l.IsChain R)
    (himp : ∀ x ∈ l, ∀ y ∈ l, R x y → R' x y) : l.IsChain R' := by
  rw [List.isChain_iff_getElem] at hc ⊢
  intro m hm
  exact himp _ (List.getElem_mem _) _ (List.getElem_mem _) (hc m hm)

theorem cleanPrefix_nodup (h : IsShield S P i j k) : (cleanPrefix h).Nodup :=
  (cutRoute_facts h).1.sublist (cleanPrefix_prefix h).sublist

theorem cleanPrefix_chain (h : IsShield S P i j k) : (cleanPrefix h).IsChain (GraphEdge P i j k) := by
  obtain ⟨t, ht⟩ := cleanPrefix_prefix h
  have := (cutRoute_facts h).2.1
  rw [← ht] at this
  exact (List.isChain_append.mp this).1

theorem commonWord_simple (h : IsShield S P i j k) :
    TypedWord.SimplePositive S.glue.interactionLaw (commonWord h) := by
  refine ⟨by rw [positions_commonWord]; exact cleanPrefix_nodup h, ?_⟩
  unfold commonWord
  rw [List.isChain_map]
  refine chain_of_mem (cleanPrefix_chain h) fun y hy x hx he => ?_
  have hk := h.lt_len
  obtain ⟨hy1, hy2⟩ := mem_cleanPrefix h hy
  obtain ⟨hx1, hx2⟩ := mem_cleanPrefix h hx
  exact routeBond h he hy1 hx1 (routeTile_agrees (by omega) (orig_or_trans h hy1) hy2)
    (routeTile_agrees (by omega) (orig_or_trans h hx1) hx2)

theorem routeNode_succ (h : IsShield S P i j k) (hc : ¬ConflictAt P i j k (pathPos P (i + 1))) :
    routeNode P i j k (pathPos P (i + 1)) = pathNode P (i + 1) := by
  have hk := h.lt_len
  have hij := h.lt_ij
  have hjk := h.le_jk
  have ha := routeTile_agrees (P := P) (i := i) (j := j) (k := k) (by omega)
    (Or.inl ⟨i + 1, le_rfl, by omega, rfl⟩) hc
  have e : (pathNode P (i + 1)).2 = routeTile P i j k (pathPos P (i + 1)) :=
    ha.1 (i + 1) le_rfl (by omega) rfl
  unfold routeNode
  rw [← e]
  rfl

/-- The first node of `R` (if any) is `P_{i+1}`. -/
theorem commonWord_head (h : IsShield S P i j k) :
    ∀ y ∈ (commonWord h).head?, y = pathNode P (i + 1) := by
  intro y hy
  obtain ⟨rest, hr⟩ := cutRoute_head h
  have hp := cleanPrefix_prefix h
  unfold commonWord at hy
  cases hcp : cleanPrefix h with
  | nil => rw [hcp] at hy; simp at hy
  | cons x t =>
    rw [hcp] at hy hp
    rw [hr] at hp
    have hx : x = pathPos P (i + 1) := (List.cons_prefix_cons.mp hp).1
    simp only [List.map_cons, List.head?_cons, Option.mem_some_iff] at hy
    subst hy hx
    have hmem : pathPos P (i + 1) ∈ cleanPrefix h := by rw [hcp]; exact List.mem_cons_self ..
    exact routeNode_succ h (mem_cleanPrefix h hmem).2

end Common

section Witness

variable {S : System 2 Label} {P : TypedPath 2 S.glue.interactionLaw} {i j k : ℕ}

/-- **Row 34, fragility in the conflict branch** (mrw. 1751–1752, 1769–1770): the appended
anchored path produces `σ ∪ W` from the seed, which carries `z.2 ≠ type(P_a)` at `pos(P_a)`. -/
theorem lastNode_fragile (htemperature : S.TemperatureOne) {parent : Node 2 (GluePort Label)}
    {W : TypedPath 2 S.glue.interactionLaw} (hW : SeedAnchored S parent W)
    {z : Node 2 (GluePort Label)} (hz : z ∈ W.nodes) {a : ℕ} (ha : a < P.nodes.length)
    (hpos : z.1 = pathPos P a) (hne : z.2 ≠ (pathNode P a).2) : FragilePath S P := by
  obtain ⟨β, -, hfin, hon, -⟩ := anchored_placementRun S htemperature hW
  refine ⟨β, hfin, pathNode P a, ?_, z.2, ?_, hne⟩
  · rw [pathNode_eq_getElem P ha]; exact List.getElem_mem ha
  · rw [show (pathNode P a).1 = z.1 from hpos.symm]; exact hon z hz

theorem RouteConflict.fragile (htemperature : S.TemperatureOne) {h : IsShield S P i j k}
    {parent : Node 2 (GluePort Label)} {R : TypedWord 2 (GluePort Label)}
    (hc : RouteConflict h parent R) : FragilePath S P := by
  have hk := h.lt_len
  rcases hc with ⟨z, W, hW, hWn, -, -, a, -, ha, hpos, hne⟩ | ⟨z, W, hW, hWn, -, -, b, -, hb, hpos, hne⟩
  · exact lastNode_fragile htemperature hW (by rw [hWn]; simp) (by omega) hpos hne
  · exact lastNode_fragile htemperature hW (by rw [hWn]; simp) (by omega) hpos hne

end Witness

section Main

variable {S : System 2 Label} {P : TypedPath 2 S.glue.interactionLaw} {i j k : ℕ}

theorem not_seed_of_closedRight_cut (h : IsShield S P i j k) {parent : Node 2 (GluePort Label)}
    (hP : SeedAnchored S parent P) {x : Position 2} (hx : h.cut.ClosedRight (scale4Position x)) :
    x ∉ S.seed.support ∧ ∀ m ≤ i, x ≠ pathPos P m := by
  refine ⟨fun hs => not_closedRight_of_strictLeft _ ((h.claim33 ⟨parent, hP⟩).1 x hs) hx,
    fun m hm e => ?_⟩
  rw [e] at hx
  exact not_closedRight_of_strictLeft _ ((h.claim33 ⟨parent, hP⟩).2 m hm) hx

theorem not_seed_of_closedRight_cutD (h : IsShield S P i j k) {parent : Node 2 (GluePort Label)}
    (hP : SeedAnchored S parent P) {x : Position 2} (hx : h.cutD.ClosedRight (scale4Position x)) :
    x ∉ S.seed.support ∧ ∀ m ≤ j, x ≠ pathPos P m := by
  refine ⟨fun hs => not_closedRight_of_strictLeft _ ((h.claim312 ⟨parent, hP⟩).1 x hs) hx,
    fun m hm e => ?_⟩
  rw [e] at hx
  exact not_closedRight_of_strictLeft _ ((h.claim312 ⟨parent, hP⟩).2 m hm) hx

theorem inventory_commonWord (h : IsShield S P i j k) {parent : Node 2 (GluePort Label)}
    (hP : SeedAnchored S parent P) : ∀ n ∈ commonWord h, n.2 ∈ S.tileSet := by
  intro n hn
  obtain ⟨x, -, rfl⟩ := List.mem_map.mp hn
  obtain ⟨m, hm, e⟩ := routeTile_mem (P := P) (i := i) (j := j) (k := k) x
  unfold routeNode; rw [← e]; exact hP.inventory m hm

/-- **Row 34, the `i`-side** (unconditional; Claim 3.3 only).  `P_{0..i} R` is seed-anchored,
`pos(R) <+: r̂`, and `R` agrees with both copies. -/
theorem common_route_i (h : IsShield S P i j k) {parent : Node 2 (GluePort Label)}
    (hP : SeedAnchored S parent P) :
    TypedWord.positions (commonWord h) <+: cutRoute h ∧
      (∀ n ∈ commonWord h, AgreesBoth P i j k n) ∧
      ∃ W : TypedPath 2 S.glue.interactionLaw, SeedAnchored S parent W ∧
        W.nodes = P.nodes.take (i + 1) ++ commonWord h := by
  have hk := h.lt_len
  have hik := h.lt_ik
  refine ⟨by rw [positions_commonWord]; exact cleanPrefix_prefix h, agrees_commonWord h, ?_⟩
  refine grow_after hP (by omega) _ (commonWord_simple h) ?_ (inventory_commonWord h hP) ?_ ?_
  · intro y hy
    rw [commonWord_head h y hy]
    exact pathNode_step P (by omega)
  · intro n hn
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hn
    exact (not_seed_of_closedRight_cut h hP ((cutRoute_facts h).2.2.2 x
      (mem_cleanPrefix h hx).1)).1
  · intro n hn
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hn
    exact (not_seed_of_closedRight_cut h hP ((cutRoute_facts h).2.2.2 x
      (mem_cleanPrefix h hx).1)).2

theorem translate_nodes_mem {v : Position 2} {R : TypedWord 2 (GluePort Label)}
    {n : Node 2 (GluePort Label)} (hn : n ∈ TypedWord.translate v R) :
    ∃ m ∈ R, n = Node.translate v m := by
  obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hn
  exact ⟨m, hm, rfl⟩

/-- **Row 34, the `j`-side** (needs row 33).  `P_{0..j}(R + P_iP_j)` is seed-anchored. -/
theorem common_route_j (h : IsShield S P i j k) {parent : Node 2 (GluePort Label)}
    (hP : SeedAnchored S parent P) (h33 : TranslatedRouteInD h) :
    ∃ W : TypedPath 2 S.glue.interactionLaw, SeedAnchored S parent W ∧
      W.nodes = P.nodes.take (j + 1) ++ TypedWord.translate (fwdShift P i j) (commonWord h) := by
  have hk := h.lt_len
  have hij := h.lt_ij
  have hjk := h.le_jk
  have hD : ∀ n ∈ TypedWord.translate (fwdShift P i j) (commonWord h),
      h.cutD.ClosedRight (scale4Position n.1) := by
    intro n hn
    obtain ⟨m, hm, rfl⟩ := translate_nodes_mem hn
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hm
    exact h33.vertex (mem_cleanPrefix h hx).1
  refine grow_after hP (by omega) _ ((commonWord_simple h).translate _) ?_ ?_ ?_ ?_
  · intro y hy
    have hy' : y ∈ ((commonWord h).head?).map (Node.translate (fwdShift P i j)) := by
      unfold TypedWord.translate at hy; rwa [List.head?_map] at hy
    obtain ⟨y0, hy0, rfl⟩ := Option.mem_map.mp hy'
    rw [commonWord_head h y0 hy0]
    have hs := east_seam P h.east_j h.east_i h.same_glue.symm
    show PositiveRouteStep _ _ (Position.translate (fwdShift P i j) (pathPos P (i + 1)), _)
    rw [h.fwd_succ]; exact hs
  · intro n hn
    obtain ⟨m, hm, rfl⟩ := translate_nodes_mem hn
    exact inventory_commonWord h hP m hm
  · intro n hn
    exact (not_seed_of_closedRight_cutD h hP (hD n hn)).1
  · intro n hn
    exact (not_seed_of_closedRight_cutD h hP (hD n hn)).2

/-- The first conflict position of `r̂`: `r̂ = clean ++ x :: rest` with `x` a conflict. -/
theorem exists_first_conflict (h : IsShield S P i j k) (hne : cleanPrefix h ≠ cutRoute h) :
    ∃ x rest, cutRoute h = cleanPrefix h ++ x :: rest ∧ ConflictAt P i j k x := by
  classical
  set p : Position 2 → Bool := fun x => !decide (ConflictAt P i j k x) with hp
  have e := List.takeWhile_append_dropWhile (p := p) (l := cutRoute h)
  have hd : (cutRoute h).dropWhile p ≠ [] := by
    intro hd
    rw [hd, List.append_nil] at e
    exact hne e
  refine ⟨((cutRoute h).dropWhile p).head hd, ((cutRoute h).dropWhile p).tail, ?_, ?_⟩
  · rw [List.cons_head_tail]; exact e.symm
  · have := List.head_dropWhile_not p hd
    simpa [hp] using this

theorem seam_i (h : IsShield S P i j k) :
    ∀ y ∈ (commonWord h).head?, PositiveRouteStep S.glue.interactionLaw (pathNode P i) y := by
  have hk := h.lt_len
  have hik := h.lt_ik
  intro y hy
  rw [commonWord_head h y hy]
  exact pathNode_step P (by omega)

theorem seam_j (h : IsShield S P i j k) :
    ∀ y ∈ (TypedWord.translate (fwdShift P i j) (commonWord h)).head?,
      PositiveRouteStep S.glue.interactionLaw (pathNode P j) y := by
  intro y hy
  have hy' : y ∈ ((commonWord h).head?).map (Node.translate (fwdShift P i j)) := by
    unfold TypedWord.translate at hy; rwa [List.head?_map] at hy
  obtain ⟨y0, hy0, rfl⟩ := Option.mem_map.mp hy'
  rw [commonWord_head h y0 hy0]
  have hs := east_seam P h.east_j h.east_i h.same_glue.symm
  show PositiveRouteStep _ _ (Position.translate (fwdShift P i j) (pathPos P (i + 1)), _)
  rw [h.fwd_succ]; exact hs

theorem head?_append_left {α : Type*} {l l' : List α} (hl : l ≠ []) :
    (l ++ l').head? = l.head? := by
  cases l with
  | nil => exact absurd rfl hl
  | cons a t => rfl

theorem simple_snoc {law : Model.InteractionLaw (GluePort Label)} {R : TypedWord 2 (GluePort Label)}
    {z : Node 2 (GluePort Label)} (hR : TypedWord.SimplePositive law R)
    (hz : ∀ x ∈ TypedWord.positions R, x ≠ z.1)
    (hseam : ∀ y ∈ R.getLast?, PositiveRouteStep law y z) :
    TypedWord.SimplePositive law (R ++ [z]) := by
  refine (TypedWord.simplePositive_append _ _).mpr ⟨hR, ⟨by simp [TypedWord.positions],
    List.isChain_singleton _⟩, ?_, ?_⟩
  · intro x hx y hy
    simp only [TypedWord.positions, List.map_cons, List.map_nil, List.mem_singleton] at hy
    subst hy; exact hz x hx
  · intro x hx y hy
    simp only [List.head?_cons, Option.mem_some_iff] at hy
    subst hy; exact hseam x hx

theorem pathNode_mem' {a : ℕ} (ha : a < P.nodes.length) : pathNode P a ∈ P.nodes := by
  rw [pathNode_eq_getElem P ha]; exact List.getElem_mem ha

/-- **Row 34, conflict branch** (mrw. 1715–1772, repaired S23): when `pos(R) ≠ r̂`, the
conflicting tile of the edge into the first conflict vertex is appended on one side. -/
theorem conflict_branch (h : IsShield S P i j k) {parent : Node 2 (GluePort Label)}
    (hP : SeedAnchored S parent P) (h33 : TranslatedRouteInD h)
    (hfull : cleanPrefix h ≠ cutRoute h) : RouteConflict h parent (commonWord h) := by
  have hk := h.lt_len
  have hij := h.lt_ij
  have hjk := h.le_jk
  obtain ⟨x, rest, hl, a, b, ha1, ha2, hb1, hb2, hxa, hxb, hne⟩ := exists_first_conflict h hfull
  have hx : x ∈ cutRoute h := by rw [hl]; simp
  have hxpre : x ∉ cleanPrefix h := by
    have hnd := (cutRoute_facts h).1
    rw [hl, List.nodup_append] at hnd
    exact fun hm => hnd.2.2 x hm x (List.mem_cons_self ..) rfl
  have hpref : cleanPrefix h ++ [x] <+: cutRoute h := ⟨rest, by rw [hl]; simp⟩
  have hC := (cutRoute_facts h).2.2.2 x hx
  have hDx := h33.vertex hx
  have hbx : pathPos P b = Position.translate (fwdShift P i j) x := translate_back_eq_iff.mp hxb
  rw [← hbx] at hDx
  have hRpos := positions_commonWord h
  by_cases hpn : cleanPrefix h = []
  · -- `R` is empty: the conflict is at `r̂_0 = pos(P_{i+1})`
    have hR : commonWord h = [] := by unfold commonWord; rw [hpn]; rfl
    obtain ⟨rest', hr⟩ := cutRoute_head h
    rw [hpn, List.nil_append, hr] at hl
    have hx1 : x = pathPos P (i + 1) := (List.cons.inj hl).1.symm
    have hai : a = i + 1 := pathPos_inj P (by omega) (by omega) (hxa.trans hx1)
    have hbj : b = j + 1 := pathPos_inj P (by omega) (by omega) (by rw [hbx, hx1, h.fwd_succ])
    subst hai hbj
    left
    obtain ⟨W, hW, hWn⟩ := grow_after hP (a := i) (by omega)
      [(pathPos P (i + 1), (pathNode P (j + 1)).2)]
      ⟨by simp [TypedWord.positions], List.isChain_singleton _⟩
      (by
        intro y hy
        simp only [List.head?_cons, Option.mem_some_iff] at hy
        subst hy; exact east_seam P h.east_i h.east_j h.same_glue)
      (by
        intro n hn
        simp only [List.mem_singleton] at hn
        subst hn; exact hP.inventory (pathNode P (j + 1)) (pathNode_mem' (by omega)))
      (by
        intro n hn
        simp only [List.mem_singleton] at hn
        subst hn; rw [← hx1]; exact (not_seed_of_closedRight_cut h hP hC).1)
      (by
        intro n hn
        simp only [List.mem_singleton] at hn
        subst hn; rw [← hx1]; exact (not_seed_of_closedRight_cut h hP hC).2)
    refine ⟨(pathPos P (i + 1), (pathNode P (j + 1)).2), W, hW,
      by rw [hWn, hR, List.append_nil], ?_, by rw [← hx1]; exact hC,
      i + 1, le_rfl, by omega, rfl, fun e => hne e.symm⟩
    rw [hR]
    show [pathPos P (i + 1)] <+: cutRoute h
    rw [hr]; exact ⟨rest', rfl⟩
  · -- `R` is nonempty: its last vertex `y` is joined to `x` by a route edge
    have hy := List.getLast_mem hpn
    set y := (cleanPrefix h).getLast hpn with hydef
    obtain ⟨hy1, hy2⟩ := mem_cleanPrefix h hy
    have hE : GraphEdge P i j k y x := by
      have hch := (cutRoute_facts h).2.1
      rw [hl, List.isChain_append] at hch
      exact hch.2.2 y (by rw [List.getLast?_eq_some_getLast hpn]; rfl) x rfl
    have hay := routeTile_agrees (P := P) (i := i) (j := j) (k := k) (by omega)
      (orig_or_trans h hy1) hy2
    have hRne : commonWord h ≠ [] := by unfold commonWord; simpa using hpn
    have hlast : (commonWord h).getLast? = some (routeNode P i j k y) := by
      unfold commonWord
      rw [List.getLast?_map, List.getLast?_eq_some_getLast hpn]; rfl
    have hinvR := inventory_commonWord h hP
    rcases edge_cases h hE ((cutRoute_facts h).2.2.1 y hy1).2 ((cutRoute_facts h).2.2.1 x hx).2
      with ⟨n, n', h1, h2, h3, h4, hyn, hxn, hs⟩ | ⟨n, n', h1, h2, h3, h4, hyn, hxn, hs⟩
    · -- original edge: append `P_a + P_iP_j` after `P_{0..j}(R + P_iP_j)`
      have han : a = n' := pathPos_inj P (by omega) (by omega) (hxa.trans hxn)
      subst han
      have hty : routeTile P i j k y = (pathNode P n).2 := (hay.1 n h1 h2 hyn.symm).symm
      right
      set z : Node 2 (GluePort Label) := (pathPos P b, (pathNode P a).2) with hz
      have hsimple : TypedWord.SimplePositive S.glue.interactionLaw
          (TypedWord.translate (fwdShift P i j) (commonWord h) ++ [z]) := by
        refine simple_snoc ((commonWord_simple h).translate _) ?_ ?_
        · intro x' hx' e
          obtain ⟨m, hm, rfl⟩ := TypedWord.mem_positions.mp hx'
          obtain ⟨m', hm', rfl⟩ := translate_nodes_mem hm
          obtain ⟨x'', hx'', rfl⟩ := List.mem_map.mp hm'
          have : x'' = x := Position.translate_injective _ (e.trans hbx)
          exact hxpre (this ▸ hx'')
        · intro y' hy'
          have : y' ∈ ((commonWord h).getLast?).map (Node.translate (fwdShift P i j)) := by
            unfold TypedWord.translate at hy'; rwa [List.getLast?_map] at hy'
          rw [hlast] at this
          simp only [Option.map_some, Option.mem_some_iff] at this
          subst this
          have e1 : Node.translate (fwdShift P i j) (routeNode P i j k y) =
              (Position.translate (fwdShift P i j) (pathPos P n), (pathNode P n).2) := by
            unfold routeNode Node.translate; rw [hty, hyn]
          rw [e1, hz, hbx, hxn]
          exact hs.translate _
      obtain ⟨W, hW, hWn⟩ := grow_after hP (a := j) (by omega) _ hsimple
        (by
          intro y' hy'
          rw [head?_append_left (by unfold TypedWord.translate; simpa using hRne)] at hy'
          exact seam_j h y' hy')
        (by
          intro m hm
          rcases List.mem_append.mp hm with hm | hm
          · obtain ⟨m', hm', rfl⟩ := translate_nodes_mem hm
            exact hinvR m' hm'
          · simp only [List.mem_singleton] at hm
            subst hm; exact hP.inventory (pathNode P a) (pathNode_mem' (by omega)))
        (by
          intro m hm
          rcases List.mem_append.mp hm with hm | hm
          · obtain ⟨m', hm', rfl⟩ := translate_nodes_mem hm
            obtain ⟨x', hx', rfl⟩ := List.mem_map.mp hm'
            exact (not_seed_of_closedRight_cutD h hP (h33.vertex (mem_cleanPrefix h hx').1)).1
          · simp only [List.mem_singleton] at hm
            subst hm; exact (not_seed_of_closedRight_cutD h hP hDx).1)
        (by
          intro m hm
          rcases List.mem_append.mp hm with hm | hm
          · obtain ⟨m', hm', rfl⟩ := translate_nodes_mem hm
            obtain ⟨x', hx', rfl⟩ := List.mem_map.mp hm'
            exact (not_seed_of_closedRight_cutD h hP (h33.vertex (mem_cleanPrefix h hx').1)).2
          · simp only [List.mem_singleton] at hm
            subst hm; exact (not_seed_of_closedRight_cutD h hP hDx).2)
      refine ⟨z, W, hW, by rw [hWn, List.append_assoc], ?_, hDx, b, hb1, hb2, rfl, hne⟩
      rw [hRpos]
      show cleanPrefix h ++ [Position.translate (backShift P i j) (pathPos P b)] <+: cutRoute h
      rw [hxb]; exact hpref
    · -- translated edge: append `P_b + P_jP_i` after `P_{0..i} R`
      have hbn : b = n' := pathPos_inj P (by omega) (by omega)
        (Position.translate_injective _ (hxb.trans hxn))
      subst hbn
      have hty : routeTile P i j k y = (pathNode P n).2 := (hay.2 n h1 h2 hyn.symm).symm
      left
      set z : Node 2 (GluePort Label) := (x, (pathNode P b).2) with hz
      have hsimple : TypedWord.SimplePositive S.glue.interactionLaw (commonWord h ++ [z]) := by
        refine simple_snoc (commonWord_simple h) ?_ ?_
        · intro x' hx' e
          rw [hRpos] at hx'
          have e' : x' = x := e
          exact hxpre (e' ▸ hx')
        · intro y' hy'
          rw [hlast, Option.mem_some_iff] at hy'
          subst hy'
          have e1 : routeNode P i j k y =
              (Position.translate (backShift P i j) (pathPos P n), (pathNode P n).2) := by
            unfold routeNode; rw [hty, hyn]
          rw [e1, hz, hxn]
          exact hs.translate _
      obtain ⟨W, hW, hWn⟩ := grow_after hP (a := i) (by omega) _ hsimple
        (by
          intro y' hy'
          rw [head?_append_left hRne] at hy'
          exact seam_i h y' hy')
        (by
          intro m hm
          rcases List.mem_append.mp hm with hm | hm
          · exact hinvR m hm
          · simp only [List.mem_singleton] at hm
            subst hm; exact hP.inventory (pathNode P b) (pathNode_mem' (by omega)))
        (by
          intro m hm
          rcases List.mem_append.mp hm with hm | hm
          · obtain ⟨x', hx', rfl⟩ := List.mem_map.mp hm
            exact (not_seed_of_closedRight_cut h hP
              ((cutRoute_facts h).2.2.2 x' (mem_cleanPrefix h hx').1)).1
          · simp only [List.mem_singleton] at hm
            subst hm; exact (not_seed_of_closedRight_cut h hP hC).1)
        (by
          intro m hm
          rcases List.mem_append.mp hm with hm | hm
          · obtain ⟨x', hx', rfl⟩ := List.mem_map.mp hm
            exact (not_seed_of_closedRight_cut h hP
              ((cutRoute_facts h).2.2.2 x' (mem_cleanPrefix h hx').1)).2
          · simp only [List.mem_singleton] at hm
            subst hm; exact (not_seed_of_closedRight_cut h hP hC).2)
      refine ⟨z, W, hW, by rw [hWn, List.append_assoc], ?_, hC, a, ha1, ha2, hxa.symm,
        fun e => hne e.symm⟩
      rw [hRpos]; exact hpref

/-- **Row 34 — Claim 3.14** (mrw. 1659–1772; repaired per S23/SL10).  For a seed-anchored `P`
with shield `(i, j, k)`, given row 33 (`E[r̂] + P_iP_j ⊆ D`): there is a common route word `R`
with `pos(R) <+: r̂`, agreeing with both copies `P_{i+1..k}` and `P_{j+1..k} + P_jP_i`, such that
`P_{0..i} R` and `P_{0..j}(R + P_iP_j)` are seed-anchored typed paths, and either `pos(R) = r̂`,
or `pos(R) ≠ r̂` and a conflicting tile is appended on one side (`RouteConflict`), so `P` is
fragile.  The two branches exclude each other. -/
theorem common_route_or_conflict (htemperature : S.TemperatureOne)
    {parent : Node 2 (GluePort Label)} (hP : SeedAnchored S parent P) (h : IsShield S P i j k)
    (h33 : TranslatedRouteInD h) :
    ∃ R : TypedWord 2 (GluePort Label),
      TypedWord.positions R <+: cutRoute h ∧ (∀ n ∈ R, AgreesBoth P i j k n) ∧
      (∃ W : TypedPath 2 S.glue.interactionLaw, SeedAnchored S parent W ∧
        W.nodes = P.nodes.take (i + 1) ++ R) ∧
      (∃ W : TypedPath 2 S.glue.interactionLaw, SeedAnchored S parent W ∧
        W.nodes = P.nodes.take (j + 1) ++ TypedWord.translate (fwdShift P i j) R) ∧
      (TypedWord.positions R = cutRoute h ∨
        (TypedWord.positions R ≠ cutRoute h ∧ RouteConflict h parent R ∧ FragilePath S P)) := by
  obtain ⟨hpre, hagree, hWi⟩ := common_route_i h hP
  refine ⟨commonWord h, hpre, hagree, hWi, common_route_j h hP h33, ?_⟩
  by_cases hfull : cleanPrefix h = cutRoute h
  · left; rw [positions_commonWord, hfull]
  right
  have hc : RouteConflict h parent (commonWord h) := conflict_branch h hP h33 hfull
  exact ⟨by rw [positions_commonWord]; exact hfull, hc, hc.fragile htemperature⟩

end Main

end TwoWay

end MRW20

end Tile



end

-- source: Tile.MRW20.SideRegion
section

namespace Tile

namespace MRW20

open Geometry Geometry.Planar ATAM ATAM.Paths

variable {Label : Type*} [DecidableEq Label]

section OfFn

variable {g : ℕ → Point} {L : ℕ} {hstep : ∀ n < L, UnitStep (g n) (g (n + 1))}
  {hinj : ∀ s t, s ≤ L → t ≤ L → g s = g t → s = t}

end OfFn

section Emb

variable {law : Model.InteractionLaw (GluePort Label)}

end Emb

section Shield

variable {S : System 2 Label} {P : TypedPath 2 S.glue.interactionLaw} {i j k : ℕ}

end Shield

section Core

variable {law : Model.InteractionLaw (GluePort Label)}

end Core

section State

variable {S : System 2 Label} {P : TypedPath 2 S.glue.interactionLaw} {i j k m₀ u m v s : ℕ}
  {a : ℤ} {f : ℤ → Point}

theorem StateCurveShape.fa_fst {law : Model.InteractionLaw (GluePort Label)}
    {P : TypedPath 2 law} {i j k m₀ m s : ℕ} {a : ℤ} {f : ℤ → Point}
    (hs : StateCurveShape P i j k m₀ m s a f) :
    (f a).1 = 4 * pathPos P m₀ 0 + 4 * (s * (pathPos P j 0 - pathPos P i 0)) := by
  have e0 := hs.tail 0
  simp only [Nat.cast_zero, sub_zero] at e0
  rw [e0]
  simp [domRayPt, shiftPt]

end State

section Cut

variable {S : System 2 Label} {P : TypedPath 2 S.glue.interactionLaw} {i j k m₀ u m v s : ℕ}
  {a : ℤ} {f : ℤ → Point}

theorem sideFn_L {h : IsShield S P i j k} (hst : OrdinaryState h m₀ u m v s a f) :
    sideFn P i j k u m v a f (sideLen k u m v a) = (h.cut.X1, h.cut.y1) := by
  rw [sideFn_R3 hst (by unfold sideLen; omega), ← h.cut_end]
  congr 1
  have := hst.contact.hi
  unfold sideLen
  omega

theorem IsShield.sideCut_m (h : IsShield S P i j k) (hst : OrdinaryState h m₀ u m v s a f) :
    (h.sideCut hst).m = sideLen k u m v a :=
  microPathOfFn_len (hstep := sideFn_step hst) (hinj := sideFn_inj hst)

theorem IsShield.sideCut_pt (h : IsShield S P i j k) (hst : OrdinaryState h m₀ u m v s a f)
    {n : ℕ} (hn : n ≤ sideLen k u m v a) :
    (h.sideCut hst).core.pt n = sideFn P i j k u m v a f n :=
  microPathOfFn_pt (hstep := sideFn_step hst) (hinj := sideFn_inj hst) hn

theorem IsShield.sideCut_cutPt_core (h : IsShield S P i j k)
    (hst : OrdinaryState h m₀ u m v s a f) {n : ℕ} (hn : n ≤ sideLen k u m v a) :
    (h.sideCut hst).cutPt n = sideFn P i j k u m v a f n := by
  rw [(h.sideCut hst).cutPt_core (by positivity) (by rw [h.sideCut_m]; exact_mod_cast hn),
    Int.toNat_natCast, h.sideCut_pt hst hn]

theorem IsShield.sideCut_cutPt_neg (h : IsShield S P i j k)
    (hst : OrdinaryState h m₀ u m v s a f) (r : ℕ) :
    (h.sideCut hst).cutPt (-(r : ℤ)) = f (a - r) + shiftPt P i j 1 := by
  rw [(h.sideCut hst).cutPt_ray0 (by omega), hst.shape.tail_pt r]
  have h0 : (h.sideCut hst).core.pt 0 = f a + shiftPt P i j 1 := by
    rw [h.sideCut_pt hst (Nat.zero_le _), sideFn_R1 (Nat.zero_le _)]; simp
  unfold TwoEndedCut.X0 TwoEndedCut.y0
  rw [h0]
  have hc : (h.sideCut hst).d0.coefficient = -1 := rfl
  rw [hc]
  refine Prod.ext ?_ ?_
  · simp
  · simp only [Prod.snd_add, neg_neg]; ring

theorem IsShield.sideCut_cutPt_end (h : IsShield S P i j k)
    (hst : OrdinaryState h m₀ u m v s a f) (r : ℕ) :
    (h.sideCut hst).cutPt ((sideLen k u m v a : ℤ) + r) = h.cut.cutPt (h.cut.m + r) := by
  rw [(h.sideCut hst).cutPt_ray1 (by rw [h.sideCut_m]; omega), h.cut.cutPt_ray1 (by omega)]
  have hL : (h.sideCut hst).core.pt (h.sideCut hst).m = (h.cut.X1, h.cut.y1) := by
    rw [h.sideCut_m, h.sideCut_pt hst le_rfl, sideFn_L hst]
  unfold TwoEndedCut.X1 TwoEndedCut.y1
  rw [hL]
  have hc : (h.sideCut hst).d1.coefficient = 1 := rfl
  have hc' : h.cut.d1.coefficient = 1 := rfl
  rw [hc, hc', h.sideCut_m]
  refine Prod.ext rfl ?_
  simp only [TwoEndedCut.y1]
  ring

theorem IsShield.cutPt_embPt (h : IsShield S P i j k) {t : ℕ} (h1 : 4 * i + 2 ≤ t)
    (h2 : t ≤ 4 * k + 2) : h.cut.cutPt ((t - (4 * i + 2) : ℕ) : ℤ) = embPt P t :=
  h.cutPt_walk h1 h2

/-- Points of `h_n`: `f + w`, `E[P_{u..m}] + w`, `E[P_{v..k}] ∪ [P_k, l^k(0)]`, or the north
tail `l^k` of `c` above `l^k(0)`. -/
theorem IsShield.sideCut_onCut (h : IsShield S P i j k) (hst : OrdinaryState h m₀ u m v s a f)
    {x : Point} (hx : (h.sideCut hst).OnCut x) :
    (∃ z : ℤ, z ≤ 0 ∧ x = f z + shiftPt P i j 1) ∨
      (∃ t, 4 * u ≤ t ∧ t ≤ 4 * m ∧ x = embPt P t + shiftPt P i j 1) ∨
      (∃ t, 4 * v ≤ t ∧ t ≤ 4 * k + 2 ∧ x = embPt P t) ∨
      (∃ r : ℕ, 1 ≤ r ∧ x = h.cut.cutPt (h.cut.m + r)) := by
  obtain ⟨t, rfl⟩ := hx
  have hum := hst.contact.um
  have hmv := hst.contact.mv
  have hvk := hst.contact.hi
  have ha := hst.toNat_cutoff
  rcases le_or_gt t 0 with h0 | h0
  · obtain ⟨r, rfl⟩ : ∃ r : ℕ, t = -(r : ℤ) := ⟨(-t).toNat, by omega⟩
    exact Or.inl ⟨a - r, by have := hst.shape.cutoff_nonpos; omega, h.sideCut_cutPt_neg hst r⟩
  rcases le_or_gt t (sideLen k u m v a) with hL | hL
  · obtain ⟨n, rfl⟩ : ∃ n : ℕ, t = n := ⟨t.toNat, by omega⟩
    have hn : n ≤ sideLen k u m v a := by exact_mod_cast hL
    rw [h.sideCut_cutPt_core hst hn]
    unfold sideLen at hn
    rcases le_or_gt n (-a).toNat with h1 | h1
    · exact Or.inl ⟨a + n, by omega, sideFn_R1 h1⟩
    rcases le_or_gt n ((-a).toNat + 4 * (m - u)) with h2 | h2
    · exact Or.inr (Or.inl ⟨_, by omega, by omega, sideFn_R2 hst h1.le h2⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨_, by omega, by omega, sideFn_R3 hst h2.le⟩))
  · obtain ⟨r, rfl⟩ : ∃ r : ℕ, t = (sideLen k u m v a : ℤ) + r :=
      ⟨(t - sideLen k u m v a).toNat, by omega⟩
    exact Or.inr (Or.inr (Or.inr ⟨r, by omega, h.sideCut_cutPt_end hst r⟩))

/-- **H2 + H3 ⇒ `f + P_iP_j` is strictly right of `c`** (mrw. 2052–2055).  Its south tail
`L_{m₀} + (s+1)·P_iP_j` lies east of `l^i` and avoids `c` (H3), so it is strictly right
(G1.18-cal); the finite part avoids `c` (H3) and keeps the parity (G1.6). -/
theorem OrdinaryState.fw_strictRight {h : IsShield S P i j k} (hm : IsDominant P i j k m₀)
    (hst : OrdinaryState h m₀ u m v s a f) {z : ℤ} (hz : z ≤ 0) :
    h.cut.StrictRight (f z + shiftPt P i j 1) := by
  have hv := h.vector_east
  have heast := hm.eligible.east
  have hcut := hst.shape.cutoff_nonpos
  have htail : ∀ r : ℕ, h.cut.StrictRight (f (a - r) + shiftPt P i j 1) := by
    intro r
    refine south_strictRight h.cut rfl rfl ?_ ?_
    · rw [h.cut_X0, hst.shape.tail_pt r]
      simp only [Prod.fst_add]
      rw [hst.shape.fa_fst]
      have : 0 ≤ (s : ℤ) * (pathPos P j 0 - pathPos P i 0) :=
        mul_nonneg (by positivity) (by omega)
      simp only [shiftPt]
      linarith
    · intro r'
      have e : (((f (a - r) + shiftPt P i j 1).1, (f (a - r) + shiftPt P i j 1).2 - r') : Point) =
          f (a - ((r + r' : ℕ) : ℤ)) + shiftPt P i j 1 := by
        rw [hst.shape.tail_pt r, hst.shape.tail_pt (r + r')]
        refine Prod.ext ?_ ?_
        · simp
        · simp only [Prod.snd_add]; push_cast; ring
      rw [e]
      exact hst.sep1 (by omega)
  rcases le_or_gt z a with hza | hza
  · have := htail (a - z).toNat
    rwa [show a - ((a - z).toNat : ℤ) = z by omega] at this
  · set n : ℕ := (z - a).toNat with hn
    have hstep : ∀ r < n, UnitStep (f (a + r) + shiftPt P i j 1)
        (f (a + (r + 1 : ℕ)) + shiftPt P i j 1) := by
      intro r hr
      apply unitStep_add
      have := hst.shape.step (a + r) (by omega)
      rwa [show a + ((r + 1 : ℕ) : ℤ) = a + r + 1 by push_cast; ring]
    have hpar := h.cut.pointParity_walk (fun r => f (a + r) + shiftPt P i j 1) n hstep
      (fun r hr => hst.sep1 (by omega)) n le_rfl
    simp only [Nat.cast_zero, add_zero] at hpar
    have h0 := htail 0
    simp only [Nat.cast_zero, sub_zero] at h0
    rw [show a + (n : ℤ) = z by omega] at hpar
    exact ⟨hst.sep1 hz, by rw [hpar]; exact h0.2⟩

/-- The reversed translated interval `E[P_{u..m}] + w` (core parameters `[A, A + M)`) is
strictly right of `c` (H4: it meets `c` only at its end `P_v`). -/
theorem OrdinaryState.R2_strictRight {h : IsShield S P i j k} (hm : IsDominant P i j k m₀)
    (hst : OrdinaryState h m₀ u m v s a f) {n : ℕ} (h1 : (-a).toNat ≤ n)
    (h2 : n < (-a).toNat + 4 * (m - u)) :
    h.cut.StrictRight (sideFn P i j k u m v a f n) := by
  have hk := h.lt_len
  have hum := hst.contact.um
  have hmv := hst.contact.mv
  have hvk := hst.contact.hi
  have hoff : ∀ r ≤ n - (-a).toNat, ¬h.cut.OnCut (sideFn P i j k u m v a f ((-a).toNat + r)) := by
    intro r hr hon
    rw [sideFn_R2 hst (by omega) (by omega)] at hon
    have hx := hst.contact.cut_once _ ⟨_, by omega, by omega, rfl⟩ hon
    rw [← hst.uv, ← embPt_tile P (by omega)] at hx
    have := embPt_inj P (by omega) (by omega) (add_right_cancel hx)
    omega
  have hpar := h.cut.pointParity_walk (fun r => sideFn P i j k u m v a f ((-a).toNat + r))
    (n - (-a).toNat) (fun r hr => sideFn_step hst _ (by unfold sideLen; omega)) hoff
    (n - (-a).toNat) le_rfl
  simp only [add_zero] at hpar
  rw [show (-a).toNat + (n - (-a).toNat) = n by omega] at hpar
  have h0 : sideFn P i j k u m v a f (-a).toNat = f 0 + shiftPt P i j 1 := by
    rw [sideFn_R1 le_rfl, show a + ((-a).toNat : ℤ) = 0 by have := hst.toNat_cutoff; omega]
  rw [h0] at hpar
  have hoffn := hoff (n - (-a).toNat) le_rfl
  rw [show (-a).toNat + (n - (-a).toNat) = n by omega] at hoffn
  exact ⟨hoffn, by rw [hpar]; exact (hst.fw_strictRight hm le_rfl).2⟩

/-- **Row 36d, edge containment (NEW-7 producer)**: every cut edge of `h_n` is a cut edge of
`c` or has both flanking cells right of `c` (the hypothesis of G1.11). -/
theorem IsShield.sideCut_inClosedRight (h : IsShield S P i j k) (hm : IsDominant P i j k m₀)
    (hst : OrdinaryState h m₀ u m v s a f) : h.cut.CurveInClosedRight (h.sideCut hst) := by
  rintro e ⟨t, he⟩
  have hk := h.lt_len
  have hlo := hst.contact.lo
  have hum := hst.contact.um
  have hmv := hst.contact.mv
  have hvk := hst.contact.hi
  have ha := hst.toNat_cutoff
  have hR : ∀ p q, e.Traverses p q → h.cut.StrictRight q → h.cut.RightEdge e := by
    intro p q hpq hq
    obtain ⟨f1, f2, -⟩ := h.cut.flank_parity_of_offcut hpq hq.1
    exact Or.inr ⟨by unfold TwoEndedCut.RightCell; rw [f1]; exact hq.2,
      by unfold TwoEndedCut.RightCell; rw [f2]; exact hq.2⟩
  have hswap : e.Traverses ((h.sideCut hst).cutPt (t + 1)) ((h.sideCut hst).cutPt t) := by
    rcases he with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inr ⟨h2, h1⟩
    · exact Or.inl ⟨h2, h1⟩
  rcases lt_or_ge t ((-a).toNat : ℤ) with h1 | h1
  · apply hR _ _ he
    rcases le_or_gt (t + 1) 0 with h2 | h2
    · obtain ⟨r, hr⟩ : ∃ r : ℕ, t + 1 = -(r : ℤ) := ⟨(-(t + 1)).toNat, by omega⟩
      rw [hr, h.sideCut_cutPt_neg hst]
      exact hst.fw_strictRight hm (by omega)
    · obtain ⟨n, hn⟩ : ∃ n : ℕ, t + 1 = n := ⟨(t + 1).toNat, by omega⟩
      rw [hn, h.sideCut_cutPt_core hst (by unfold sideLen; omega), sideFn_R1 (by omega)]
      exact hst.fw_strictRight hm (by omega)
  rcases lt_or_ge t (((-a).toNat + 4 * (m - u) : ℕ) : ℤ) with h2 | h2
  · obtain ⟨n, hn⟩ : ∃ n : ℕ, t = n := ⟨t.toNat, by omega⟩
    apply hR _ _ hswap
    rw [hn, h.sideCut_cutPt_core hst (by unfold sideLen; omega)]
    exact hst.R2_strictRight hm (by omega) (by omega)
  rcases lt_or_ge t (sideLen k u m v a : ℤ) with h3 | h3
  · left
    obtain ⟨n, hn⟩ : ∃ n : ℕ, t = n := ⟨t.toNat, by omega⟩
    have hnL : n < sideLen k u m v a := by omega
    unfold sideLen at hnL
    refine ⟨((4 * v + (n - (-a).toNat - 4 * (m - u)) - (4 * i + 2) : ℕ) : ℤ), ?_⟩
    rw [h.cutPt_embPt (by omega) (by omega),
      show (((4 * v + (n - (-a).toNat - 4 * (m - u)) - (4 * i + 2) : ℕ) : ℤ) + 1) =
        ((4 * v + (n + 1 - (-a).toNat - 4 * (m - u)) - (4 * i + 2) : ℕ) : ℤ) by omega,
      h.cutPt_embPt (by omega) (by omega)]
    have e1 := h.sideCut_cutPt_core hst (n := n) (by unfold sideLen; omega)
    have e2 := h.sideCut_cutPt_core hst (n := n + 1) (by unfold sideLen; omega)
    rw [sideFn_R3 hst (by omega)] at e1 e2
    rw [hn, e1, show ((n : ℤ) + 1) = ((n + 1 : ℕ) : ℤ) by push_cast; ring, e2] at he
    exact he
  · left
    obtain ⟨r, hr⟩ : ∃ r : ℕ, t = (sideLen k u m v a : ℤ) + r :=
      ⟨(t - sideLen k u m v a).toNat, by omega⟩
    refine ⟨h.cut.m + r, ?_⟩
    rw [hr, h.sideCut_cutPt_end hst,
      show (sideLen k u m v a : ℤ) + r + 1 = (sideLen k u m v a : ℤ) + ((r + 1 : ℕ) : ℤ) by
        push_cast; ring, h.sideCut_cutPt_end hst] at he
    rw [show ((h.cut.m : ℤ) + r + 1) = (h.cut.m : ℤ) + ((r + 1 : ℕ) : ℤ) by push_cast; ring]
    exact he

/-- **Row 36d** (I4, mrw. 2016–2097; F2 §1.1).  `H_n ⊆ C`, and a micro point of
`E[P_{i+1..k}]` lies in `H_n` iff it lies in `E[P_{v..k}]`. -/
theorem IsShield.side_facts (h : IsShield S P i j k) (hm : IsDominant P i j k m₀)
    (hst : OrdinaryState h m₀ u m v s a f) :
    (∀ x, (h.sideCut hst).ClosedRight x → h.cut.ClosedRight x) ∧
      ∀ t, 4 * (i + 1) ≤ t → t ≤ 4 * k →
        ((h.sideCut hst).ClosedRight (embPt P t) ↔ 4 * v ≤ t) := by
  have hk := h.lt_len
  have hlo := hst.contact.lo
  have hum := hst.contact.um
  have hmv := hst.contact.mv
  have hvk := hst.contact.hi
  have ha := hst.toNat_cutoff
  set σ := h.sideCut hst
  -- a cell left of both cuts
  obtain ⟨B, hB⟩ : ∃ B : ℤ, (∀ t ≤ h.cut.m, B ≤ (h.cut.core.pt t).1) ∧
      ∀ t ≤ σ.m, B ≤ (σ.core.pt t).1 := by
    refine ⟨-(∑ t ∈ Finset.range (h.cut.m + 1), |(h.cut.core.pt t).1| +
      ∑ t ∈ Finset.range (σ.m + 1), |(σ.core.pt t).1|), fun t ht => ?_, fun t ht => ?_⟩
    · have h1 := Finset.single_le_sum (f := fun t => |(h.cut.core.pt t).1|)
        (fun _ _ => abs_nonneg _) (Finset.mem_range.mpr (Nat.lt_succ_of_le ht))
      have h2 : 0 ≤ ∑ t ∈ Finset.range (σ.m + 1), |(σ.core.pt t).1| :=
        Finset.sum_nonneg (fun _ _ => abs_nonneg _)
      have h3 := neg_abs_le (h.cut.core.pt t).1
      linarith
    · have h1 := Finset.single_le_sum (f := fun t => |(σ.core.pt t).1|)
        (fun _ _ => abs_nonneg _) (Finset.mem_range.mpr (Nat.lt_succ_of_le ht))
      have h2 : 0 ≤ ∑ t ∈ Finset.range (h.cut.m + 1), |(h.cut.core.pt t).1| :=
        Finset.sum_nonneg (fun _ _ => abs_nonneg _)
      have h3 := neg_abs_le (σ.core.pt t).1
      linarith
  have hwc : h.cut.LeftCell (B - 1, 0) :=
    (h.cut.g1_7.2.2.2.2.2.2.2 ⟨rfl, rfl⟩).1 _ (fun t ht => by have := hB.1 t ht; dsimp only; omega)
  have hws : σ.LeftCell (B - 1, 0) :=
    (σ.g1_7.2.2.2.2.2.2.2 ⟨rfl, rfl⟩).1 _ (fun t ht => by have := hB.2 t ht; dsimp only; omega)
  have hmix : h.cut.d0 ≠ h.cut.d1 := by show AxisSign.negative ≠ AxisSign.positive; decide
  have hmixs : σ.d0 ≠ σ.d1 := by show AxisSign.negative ≠ AxisSign.positive; decide
  have nest := h.cut.g1_11 σ hmix hmixs (h.sideCut_inClosedRight hm hst) _ hwc hws
  refine ⟨nest.2.2.1, fun t h1 h2 => ⟨fun hR => ?_, fun hv => ?_⟩⟩
  · by_contra hlt
    push_neg at hlt
    have hon : h.cut.OnCut (embPt P t) := h.onCut_embPt (by omega) (by omega)
    have hnot : ¬σ.OnCut (embPt P t) := by
      intro hs
      rcases h.sideCut_onCut hst hs with ⟨z, hz, e⟩ | ⟨t', h1', h2', e⟩ | ⟨t', h1', h2', e⟩ |
          ⟨r, hr, e⟩
      · exact hst.sep1 hz (e ▸ hon)
      · have hx := hst.contact.cut_once _ ⟨t', h1', h2', e⟩ hon
        rw [← embPt_tile P (by omega)] at hx
        have := embPt_inj P (by omega) (by omega) hx
        omega
      · have := embPt_inj P (by omega) (by omega) e
        omega
      · rw [← h.cutPt_embPt (by omega) (by omega)] at e
        have := h.cut.cutPt_injective e
        rw [h.cut_m] at this
        omega
    have hL := nest.2.2.2.2 _ hon hnot
    rcases hR with hR | hR
    · exact hnot hR
    · have e := hL.2.symm.trans hR.2
      have hz : ∀ x : ZMod 2, x ≠ x + 1 := by decide
      exact hz _ e
  · left
    refine ⟨((((-a).toNat + 4 * (m - u) + (t - 4 * v)) : ℕ) : ℤ), ?_⟩
    rw [h.sideCut_cutPt_core hst (by unfold sideLen; omega), sideFn_R3 hst (by omega)]
    congr 1
    omega

end Cut

end MRW20

end Tile



end

-- source: Tile.MRW20.Init
section

namespace Tile

namespace MRW20

namespace Init

open Geometry Geometry.Planar ATAM ATAM.Paths Route TwoWay

variable {Label : Type*} [DecidableEq Label]

theorem rv_eq {r : List (Position 2)} {n : ℕ} (hn : n < r.length) : rv r n = r[n] := by
  unfold rv; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hn, Option.getD_some]

variable {S : System 2 Label} {P : TypedPath 2 S.glue.interactionLaw} {i j k : ℕ}

theorem rv_zero (h : IsShield S P i j k) : rv (cutRoute h) 0 = pathPos P (i + 1) := by
  obtain ⟨rest, hr⟩ := cutRoute_head h
  rw [hr]; rfl

/-- **Row 35a — the initial contact** (mrw. 1828–1849; repair: maximise the route index `a`).
If `pos(P_{m₀})` is a vertex of `r̂` and `j < k`, then `P_{m₀}` is at a unique route index
`b > 0`, there is a largest route index `a < b` with a translated contact, its source index `v₀`
is unique, and no route index strictly between `a` and `b` has a translated contact. -/
theorem initial_contact (h : IsShield S P i j k) (hjk : j < k) {m₀ : ℕ}
    (hm : IsDominant P i j k m₀) (hb : pathPos P m₀ ∈ cutRoute h) :
    ∃ b a v₀, b < (cutRoute h).length ∧ a < b ∧ rv (cutRoute h) b = pathPos P m₀ ∧
      Contact h a v₀ ∧
      (∀ b', b' < (cutRoute h).length → rv (cutRoute h) b' = pathPos P m₀ → b' = b) ∧
      (∀ v, Contact h a v → v = v₀) ∧
      ∀ a', a < a' → a' < b → ∀ v, ¬Contact h a' v := by
  classical
  have hk := h.lt_len
  have hij := h.lt_ij
  have h35 := h.claim35 hjk hm
  have hmk := hm.eligible.hi
  obtain ⟨b, hbl, hbget⟩ := List.mem_iff_getElem.mp hb
  have hrb : rv (cutRoute h) b = pathPos P m₀ := by rw [rv_eq hbl]; exact hbget
  have hb0 : b ≠ 0 := by
    rintro rfl
    rw [rv_zero h] at hrb
    have := pathPos_inj P (by omega) (by omega) hrb
    omega
  have hc0 : Contact h 0 (j + 1) := ⟨by omega, hjk, by rw [rv_zero h, h.fwd_succ]⟩
  let F : Finset ℕ := (Finset.range b).filter fun a => ∃ v, Contact h a v
  have h0F : 0 ∈ F := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), _, hc0⟩
  obtain ⟨a, haF, hmax⟩ := F.exists_max_image id ⟨0, h0F⟩
  obtain ⟨hab, v₀, hv₀⟩ := Finset.mem_filter.mp haF
  rw [Finset.mem_range] at hab
  refine ⟨b, a, v₀, hbl, hab, hrb, hv₀, ?_, ?_, ?_⟩
  · intro b' hb' hrb'
    rw [rv_eq hb'] at hrb'
    exact ((cutRoute_facts h).1.getElem_inj_iff).mp (hrb'.trans hbget.symm)
  · rintro v ⟨-, hv2, hv⟩
    have := hv₀.2.1
    exact pathPos_inj P (by omega) (by omega) (hv.symm.trans hv₀.2.2)
  · intro a' ha' ha'b v hc
    have := hmax a' (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ha'b, v, hc⟩)
    simp only [id] at this
    omega

/-- **Row 35a/35, index `b`** (Claim 3.6 (2), `n = 1`): `P_{m₀} + P_iP_j` is not a tile of
`P_{i+1..k}`. -/
theorem no_contact_m0 (h : IsShield S P i j k) {m₀ : ℕ} (hm : IsDominant P i j k m₀) (v : ℕ)
    (hv1 : i + 1 ≤ v) (hv2 : v ≤ k) :
    Position.translate (fwdShift P i j) (pathPos P m₀) ≠ pathPos P v := by
  have hk := h.lt_len
  intro e
  have h36 := (h.claim36 hm).2 1 one_pos (4 * v) (by omega) (by omega)
  apply h36
  rw [embPt_tile P (by omega), ← e]
  simp only [domRayShift, Set.mem_ofPred_eq, scale4Position, Position.translate, fwdShift,
    Pi.add_apply, Pi.sub_apply, Nat.cast_one, one_mul]
  omega

/-- **Row 35a with index `b`** (tile-level Conclusion 4 of Claim 3.15): no route index in
`(a, b]` has a translated contact. -/
theorem initial_contact_upto_b (h : IsShield S P i j k) (hjk : j < k) {m₀ : ℕ}
    (hm : IsDominant P i j k m₀) (hb : pathPos P m₀ ∈ cutRoute h) :
    ∃ b a v₀, b < (cutRoute h).length ∧ a < b ∧ rv (cutRoute h) b = pathPos P m₀ ∧
      Contact h a v₀ ∧ (∀ v, Contact h a v → v = v₀) ∧
      ∀ a', a < a' → a' ≤ b → ∀ v, ¬Contact h a' v := by
  obtain ⟨b, a, v₀, hbl, hab, hrb, hc, -, huniq, hlater⟩ := initial_contact h hjk hm hb
  refine ⟨b, a, v₀, hbl, hab, hrb, hc, huniq, fun a' ha' ha'b v hc' => ?_⟩
  rcases lt_or_eq_of_le ha'b with hlt | rfl
  · exact hlater a' ha' hlt v hc'
  · obtain ⟨hv1, hv2, e⟩ := hc'
    rw [hrb] at e
    exact no_contact_m0 h hm v hv1 hv2 e

/-- **Row 35, `v₀ ≥ j + 1`** (mrw. 1899–1901 in the paper's case analysis; here direct):
given row 33, every translated route vertex is in `D`, and Claim 3.12 puts `P_{0..j}` strictly
left of `d`. -/
theorem contact_ge_succ_j (h : IsShield S P i j k) {parent : Node 2 (GluePort Label)}
    (hP : SeedAnchored S parent P) (h33 : TranslatedRouteInD h) {a v : ℕ}
    (ha : a < (cutRoute h).length) (hc : Contact h a v) : j + 1 ≤ v := by
  obtain ⟨-, -, e⟩ := hc
  have hD := h33.vertex (List.getElem_mem ha)
  rw [← rv_eq ha, e] at hD
  by_contra hlt
  exact not_closedRight_of_strictLeft _ ((h.claim312 ⟨parent, hP⟩).2 v (by omega)) hD

/-- **Row 35, Conclusion 2, typed** (mrw. 1798–1799, 1833–1846): in the clean branch, if the
contact vertex `R_a` is `pos(P_{u₀})` with `i+1 ≤ u₀ ≤ k` and `v₀ ≥ j + 1`, then
`P_{u₀} = P_{v₀} + P_jP_i` as typed nodes. -/
theorem seam_typed (h : IsShield S P i j k) (hfull : cleanPrefix h = cutRoute h) {a u₀ v₀ : ℕ}
    (ha : a < (cutRoute h).length) (hc : Contact h a v₀) (hv : j + 1 ≤ v₀)
    (hu1 : i + 1 ≤ u₀) (hu2 : u₀ ≤ k) (hu : rv (cutRoute h) a = pathPos P u₀) :
    pathNode P u₀ = Node.translate (backShift P i j) (pathNode P v₀) := by
  have hk := h.lt_len
  obtain ⟨-, hv2, e⟩ := hc
  have hmem : rv (cutRoute h) a ∈ cleanPrefix h := by
    rw [hfull, rv_eq ha]; exact List.getElem_mem ha
  obtain ⟨-, hnc⟩ := mem_cleanPrefix h hmem
  have hback : Position.translate (backShift P i j) (pathPos P v₀) = pathPos P u₀ := by
    rw [translate_back_eq_iff, ← hu]; exact e.symm
  refine Prod.ext hback.symm ?_
  by_contra hne
  exact hnc ⟨u₀, v₀, hu1, hu2, hv, hv2, hu.symm, hback.trans hu.symm, hne⟩

section Crossing

theorem segPt_rev (A B : Position 2) {l : ℕ} (hl : l ≤ 4) : segPt B A l = segPt A B (4 - l) := by
  simp only [segPt, Prod.mk.injEq]
  constructor <;> (push_cast [Nat.cast_sub hl]; ring)

theorem segPt_interior_ne {A B : Position 2} (hAB : Adjacent A B) {l : ℕ} (hl1 : 1 ≤ l)
    (hl3 : l ≤ 3) (X : Position 2) : segPt A B l ≠ scale4Position X := by
  intro e
  rcases segPt_cases hAB with ⟨-, -, e'⟩ | ⟨-, -, e'⟩ | ⟨-, -, e'⟩ | ⟨-, -, e'⟩ <;>
    rw [e'] at e <;> simp only [scale4Position, Prod.mk.injEq] at e <;> omega

/-- Edges of the route off `P_i` are source bonds of one of the two copies, in either
orientation. -/
theorem bond_cases (h : IsShield S P i j k) {y x : Position 2} (he : GraphEdge P i j k y x)
    (hy : y ≠ pathPos P i) (hx : x ≠ pathPos P i) :
    (∃ a, i + 1 ≤ a ∧ a < k ∧ ((y = pathPos P a ∧ x = pathPos P (a + 1)) ∨
      (y = pathPos P (a + 1) ∧ x = pathPos P a))) ∨
    ∃ a, j + 1 ≤ a ∧ a < k ∧
      ((y = Position.translate (backShift P i j) (pathPos P a) ∧
          x = Position.translate (backShift P i j) (pathPos P (a + 1))) ∨
        (y = Position.translate (backShift P i j) (pathPos P (a + 1)) ∧
          x = Position.translate (backShift P i j) (pathPos P a))) := by
  rcases he with hE | ⟨n, hn1, hn2, hE⟩ | ⟨n, hn1, hn2, hE⟩
  · rcases Sym2.eq_iff.mp hE with ⟨rfl, -⟩ | ⟨-, rfl⟩
    · exact absurd rfl hy
    · exact absurd rfl hx
  · exact Or.inl ⟨n, hn1, hn2, Sym2.eq_iff.mp hE⟩
  · exact Or.inr ⟨n, hn1, hn2, Sym2.eq_iff.mp hE⟩

/-- A route vertex on the closed ray `L_{m₀}` is `pos(P_{m₀})` (Claim 3.6). -/
theorem onL_vertex (h : IsShield S P i j k) {m₀ : ℕ} (hm : IsDominant P i j k m₀) {y : Position 2}
    (hv : GraphVertex P i j k y) (hy : y ≠ pathPos P i) (hL : scale4Position y ∈ domRay P m₀) :
    y = pathPos P m₀ := by
  have hk := h.lt_len
  have hij := h.lt_ij
  rcases hv with rfl | ⟨n, h1, h2, rfl⟩ | ⟨n, h1, h2, rfl⟩
  · exact absurd rfl hy
  · have := (h.claim36 hm).1 (4 * n) (by omega) (by omega) (by rw [embPt_tile P (by omega)]; exact hL)
    rw [embPt_tile P (by omega)] at this
    exact scale4Position_injective this
  · exfalso
    apply (h.claim36 hm).2 1 one_pos (4 * n) (by omega) (by omega)
    rw [embPt_tile P (by omega)]
    obtain ⟨hL1, hL2⟩ := hL
    simp only [scale4Position, Position.translate, backShift, Pi.add_apply, Pi.sub_apply] at hL1 hL2
    simp only [domRayShift, Set.mem_ofPred_eq, scale4Position, Nat.cast_one, one_mul]
    omega

/-- No interior micro point of a route bond is on the closed ray `L_{m₀}` (Claim 3.6). -/
theorem onL_bond (h : IsShield S P i j k) {m₀ : ℕ} (hm : IsDominant P i j k m₀) {y x : Position 2}
    (he : GraphEdge P i j k y x) (hy : y ≠ pathPos P i) (hx : x ≠ pathPos P i) {l : ℕ}
    (hl1 : 1 ≤ l) (hl3 : l ≤ 3) : segPt y x l ∉ domRay P m₀ := by
  have hk := h.lt_len
  have hij := h.lt_ij
  intro hL
  rcases bond_cases h he hy hx with ⟨a, ha1, ha2, hyx⟩ | ⟨a, ha1, ha2, hyx⟩
  · obtain ⟨t, ht1, ht2, et⟩ : ∃ t, 4 * (i + 1) ≤ t ∧ t ≤ 4 * k ∧ segPt y x l = embPt P t := by
      rcases hyx with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨4 * a + l, by omega, by omega, (embPt_bond P (by omega) (by omega)).symm⟩
      · refine ⟨4 * a + (4 - l), by omega, by omega, ?_⟩
        rw [segPt_rev _ _ (by omega), embPt_bond P (by omega) (by omega)]
    have := (h.claim36 hm).1 t ht1 ht2 (by rw [← et]; exact hL)
    exact segPt_interior_ne (GraphEdge.adjacent hk he h.lt_ik) hl1 hl3 _ (et.trans this)
  · obtain ⟨t, ht1, ht2, et⟩ : ∃ t, 4 * (i + 1) ≤ t ∧ t ≤ 4 * k ∧
        (segPt y x l).1 = 4 * backShift P i j 0 + (embPt P t).1 ∧
        (segPt y x l).2 = 4 * backShift P i j 1 + (embPt P t).2 := by
      rcases hyx with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · refine ⟨4 * a + l, by omega, by omega, ?_⟩
        rw [embPt_bond P (by omega) (by omega)]
        simp only [segPt, Position.translate, Pi.add_apply]
        constructor <;> ring
      · refine ⟨4 * a + (4 - l), by omega, by omega, ?_⟩
        rw [embPt_bond P (by omega) (by omega), ← segPt_rev _ _ (by omega)]
        simp only [segPt, Position.translate, Pi.add_apply]
        constructor <;> ring
    apply (h.claim36 hm).2 1 one_pos t ht1 ht2
    obtain ⟨hL1, hL2⟩ := hL
    obtain ⟨e1, e2⟩ := et
    simp only [domRayShift, Set.mem_ofPred_eq, Nat.cast_one, one_mul]
    simp only [backShift, Pi.sub_apply] at e1 e2
    constructor <;> omega

/-- The micro walk of the route `r` (`walkPt` along `r`, point `n mod 4` of bond `n / 4`). -/
theorem walk_onL (h : IsShield S P i j k) {m₀ : ℕ} (hm : IsDominant P i j k m₀) {t : ℕ}
    (ht : t ≤ 4 * ((route h).length - 1))
    (hL : walkPt (rv (route h)) 0 t ∈ domRay P m₀) : pathPos P m₀ ∈ route h := by
  have hqne := route_ne_nil h
  have hlen : 0 < (route h).length := List.length_pos_iff.mpr hqne
  obtain ⟨-, hch, hvert, -⟩ := route_facts h
  by_cases hl : t % 4 = 0
  · rw [walkPt_of_mod hl, zero_add] at hL
    have hc : t / 4 < (route h).length := by omega
    rw [rv_eq hc] at hL
    have hmem := List.getElem_mem hc
    have := onL_vertex h hm (hvert _ hmem).1 (hvert _ hmem).2 hL
    rw [← this]; exact hmem
  · exfalso
    have hc : t / 4 + 1 < (route h).length := by omega
    unfold walkPt at hL
    rw [zero_add, rv_eq (by omega), rv_eq hc] at hL
    have he := List.isChain_iff_getElem.mp hch (t / 4) hc
    exact onL_bond h hm he (hvert _ (List.getElem_mem _)).2 (hvert _ (List.getElem_mem _)).2
      (by omega) (by omega) hL

/-- The cut `c^{m₀}` from `pos(P_{m₀})` on is the cut `c` shifted by `4m₀ − 4i − 2`. -/
theorem dom_cutPt_shift (h : IsShield S P i j k) {m₀ : ℕ} (hm : IsDominant P i j k m₀) {s : ℤ}
    (hs : 0 ≤ s) :
    (h.dominantCut hm).cutPt s = h.cut.cutPt (s + ((4 * m₀ - (4 * i + 2) : ℕ) : ℤ)) := by
  have hk := h.lt_len
  have hlo := hm.eligible.lo
  have hhi := hm.eligible.hi
  have hκm : (h.dominantCut hm).m = 4 * (k - m₀) + 2 := h.domCore_len hm
  have hcm : h.cut.m = 4 * (k - i) := h.cut_m
  by_cases hsm : s ≤ (h.dominantCut hm).m
  · rw [hκm] at hsm
    rw [(h.dominantCut hm).cutPt_core hs (by rw [hκm]; exact hsm),
      h.cut.cutPt_core (by omega) (by rw [hcm]; omega)]
    show (h.domCore hm).pt _ = (glueCore (positionPath P) h.lt_ik.le h.len_pos).pt _
    rw [h.domCore_pt hm (by omega), glueCore_pt _ _ _ (by omega)]
    show embPt P _ = embPt P _
    congr 1
    omega
  · rw [hκm] at hsm
    rw [(h.dominantCut hm).cutPt_ray1 (by rw [hκm]; omega),
      h.cut.cutPt_ray1 (by rw [hcm]; omega)]
    have e1 : (h.dominantCut hm).core.pt (h.dominantCut hm).m =
        scale4Midpoint (pathPos P k) (pathPos P (k + 1)) := by
      show (h.domCore hm).pt (h.domCore hm).len = _
      rw [h.domCore_len, h.domCore_pt hm le_rfl,
        show 4 * m₀ + (4 * (k - m₀) + 2) = 4 * k + 2 by omega, embPt_bond P hk (by norm_num),
        segPt_two]
    have e2 : h.cut.core.pt h.cut.m =
        scale4Midpoint ((positionPath P).vertexAt k) ((positionPath P).vertexAt (k + 1)) :=
      glueCut_end
    rw [positionPath_vertexAt P (by omega), positionPath_vertexAt P hk] at e2
    unfold TwoEndedCut.X1 TwoEndedCut.y1
    rw [e1, e2]
    have hc1 : (h.dominantCut hm).d1.coefficient = 1 := rfl
    have hc2 : h.cut.d1.coefficient = 1 := rfl
    rw [hc1, hc2, hκm, hcm]
    refine Prod.ext rfl ?_
    show _ + 1 * (s - ((4 * (k - m₀) + 2 : ℕ) : ℤ)) =
      _ + 1 * (s + ((4 * m₀ - (4 * i + 2) : ℕ) : ℤ) - ((4 * (k - i) : ℕ) : ℤ))
    omega

/-- **Row 35 (Claim 3.15, mrw. 1805–1825), first paragraph.**  In the prefix normal form
`|P| = k + 2`, for a producible `P` with `j < k`, the route `r` passes through `pos(P_{m₀})`.
The micro walk along `r` followed by the terminal half segment starts strictly left of
`c^{m₀}` (at `pos(P_{i+1})`, `split_minus`) and ends on its north tail; at the first contact
the walk is either on the closed ray `L_{m₀}`, where Claim 3.6 leaves only the vertex
`pos(P_{m₀})`, or on the common arc of `c` and `c^{m₀}`, where the incoming step, a
`RightEdge` of `c` (row 28), would be a cut edge of `c^{m₀}` or have right flanks for
`c^{m₀}` (G1.12), against the strict left side of its start. -/
theorem m0_mem_route (h : IsShield S P i j k) (hP : ProduciblePath S P)
    (hlen : P.nodes.length = k + 2) (hjk : j < k) {m₀ : ℕ} (hm : IsDominant P i j k m₀) :
    pathPos P m₀ ∈ route h := by
  classical
  have hk := h.lt_len
  have hik := h.lt_ik
  have h35 := h.claim35 hjk hm
  have hmk := hm.eligible.hi
  have hqne := route_ne_nil h
  have hqlen : 0 < (route h).length := List.length_pos_iff.mpr hqne
  obtain ⟨-, hch, hvert, -⟩ := route_facts h
  have hadm := qStar_admissible h
  -- the last route vertex and the terminal condition
  have hlastq : (route h).getLast? = some (rv (route h) ((route h).length - 1)) := by
    rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega), rv_eq (by omega)]
  have hlast : lastPos (qStar h) = rv (route h) ((route h).length - 1) := by
    unfold lastPos
    rw [qStar_eq_cons h]
    obtain ⟨y, q', hq'⟩ := List.exists_cons_of_ne_nil hqne
    rw [hq'] at hlastq ⊢
    rw [List.getLast?_cons_cons, hlastq]; rfl
  set q := route h with hq
  set N := q.length - 1 with hN
  set L := rv q N with hL
  have hadj : ∀ c, c < N → Adjacent (rv q c) (rv q (c + 1)) := fun c hc => by
    rw [rv_eq (by omega), rv_eq (by omega)]
    exact GraphEdge.adjacent hk (List.isChain_iff_getElem.mp hch c (by omega)) hik
  obtain ⟨hT1, hT2⟩ := hadm.terminal
  rw [hlast] at hT1 hT2
  set X := (glueMid P k).1 with hX
  set Y := (glueMid P k).2 with hY
  set σ : ℤ := if X = 4 * L 0 + 2 then 1 else -1 with hσ
  have hσX : X = 4 * L 0 + 2 * σ ∧ (σ = 1 ∨ σ = -1) := by
    by_cases hx : X = 4 * L 0 + 2
    · rw [hσ, if_pos hx]; exact ⟨by omega, Or.inl rfl⟩
    · rw [hσ, if_neg hx]; exact ⟨by omega, Or.inr rfl⟩
  let β : ℕ → Point := fun t =>
    if t ≤ 4 * N then walkPt (rv q) 0 t else (4 * L 0 + σ * ((t - 4 * N : ℕ) : ℤ), 4 * L 1)
  have hβw : ∀ t, t ≤ 4 * N → β t = walkPt (rv q) 0 t := fun t ht => if_pos ht
  have hβt : ∀ t, 4 * N < t → β t = (4 * L 0 + σ * ((t - 4 * N : ℕ) : ℤ), 4 * L 1) :=
    fun t ht => if_neg (by omega)
  have hβN : β (4 * N) = (4 * L 0, 4 * L 1) := by
    rw [hβw _ le_rfl, walkPt_of_mod (by omega), zero_add, Nat.mul_div_cancel_left _ (by norm_num)]
    rfl
  have hstep : ∀ t < 4 * N + 2, UnitStep (β t) (β (t + 1)) := by
    intro t ht
    by_cases h1 : t + 1 ≤ 4 * N
    · rw [hβw _ (by omega), hβw _ h1]
      exact walkPt_unitStep (by simpa only [zero_add] using hadj (t / 4) (by omega))
    · by_cases h2 : t = 4 * N
      · subst h2
        rw [hβN, hβt _ (by omega), show 4 * N + 1 - 4 * N = 1 by omega]
        unfold UnitStep
        rcases hσX.2 with e | e <;> rw [e] <;> push_cast <;> omega
      · rw [hβt _ (by omega), hβt _ (by omega), show t = 4 * N + 1 by omega,
          show 4 * N + 1 - 4 * N = 1 by omega, show 4 * N + 1 + 1 - 4 * N = 2 by omega]
        unfold UnitStep
        rcases hσX.2 with e | e <;> rw [e] <;> push_cast <;> omega
  -- the start is strictly left of `c^{m₀}`
  have hβ0 : β 0 = scale4Position (pathPos P (i + 1)) := by
    rw [hβw _ (Nat.zero_le _), walkPt_of_mod (by norm_num), zero_add, Nat.zero_div]
    obtain ⟨rest, hr⟩ := route_head h
    rw [hq, hr]; rfl
  have hS : (h.dominantCut hm).StrictLeft (β 0) := by
    rw [hβ0]; exact (h.split_minus hP hlen hm (i + 1) le_rfl h35.le).2 h35
  -- the end is on the north tail of `c^{m₀}`
  have e1 : (h.dominantCut hm).core.pt (h.dominantCut hm).m = glueMid P k := by
    show (h.domCore hm).pt (h.domCore hm).len = _
    rw [h.domCore_len, h.domCore_pt hm le_rfl,
      show 4 * m₀ + (4 * (k - m₀) + 2) = 4 * k + 2 by omega, embPt_bond P hk (by norm_num),
      segPt_two]
    rfl
  have hend : (h.dominantCut hm).OnCut (β (4 * N + 2)) := by
    rw [hβt _ (by omega), show 4 * N + 2 - 4 * N = 2 by omega]
    refine ⟨(h.dominantCut hm).m + ((4 * L 1 - Y).toNat : ℤ), ?_⟩
    rw [TwoEndedCut.cutPt_ray1']
    unfold TwoEndedCut.X1 TwoEndedCut.y1
    rw [e1]
    have hc1 : (h.dominantCut hm).d1.coefficient = 1 := rfl
    rw [hc1]
    refine Prod.ext ?_ ?_
    · show X = _; push_cast; omega
    · show Y + 1 * ((4 * L 1 - Y).toNat : ℤ) = 4 * L 1; omega
  -- the first contact
  have hex : ∃ t, t ≤ 4 * N + 2 ∧ (h.dominantCut hm).OnCut (β t) := ⟨_, le_rfl, hend⟩
  set ts := Nat.find hex with hts
  obtain ⟨hts1, hts2⟩ : ts ≤ 4 * N + 2 ∧ (h.dominantCut hm).OnCut (β ts) := Nat.find_spec hex
  have hmin : ∀ t, t < ts → ¬(h.dominantCut hm).OnCut (β t) := fun t ht hc =>
    Nat.find_min hex ht ⟨by omega, hc⟩
  have hts0 : 0 < ts := by
    rcases Nat.eq_zero_or_pos ts with e | e
    · exact absurd (e ▸ hts2) hS.1
    · exact e
  have hp : (h.dominantCut hm).StrictLeft (β (ts - 1)) := by
    have hw := (h.dominantCut hm).pointParity_walk β (ts - 1)
      (fun t ht => hstep t (by omega)) (fun t ht => hmin t (by omega)) (ts - 1) le_rfl
    exact ⟨hmin _ (by omega), by rw [hw]; exact hS.2⟩
  -- contact on the closed ray `L_{m₀}`
  have onL : β ts ∈ domRay P m₀ → pathPos P m₀ ∈ q := by
    intro hLz
    by_cases hw : ts ≤ 4 * N
    · rw [hβw _ hw] at hLz; exact walk_onL h hm hw hLz
    · exfalso
      rw [hβt _ (by omega)] at hLz
      obtain ⟨hL1, -⟩ := hLz
      simp only at hL1
      have : ts - 4 * N = 1 ∨ ts - 4 * N = 2 := by omega
      rcases this with e | e <;> rw [e] at hL1 <;> rcases hσX.2 with e' | e' <;> rw [e'] at hL1 <;>
        push_cast at hL1 <;> omega
  -- contact on the common arc: impossible
  have arc : ∀ s : ℤ, 1 ≤ s → (h.dominantCut hm).cutPt s = β ts → False := by
    intro s hs1 hzs
    set D : ℤ := ((4 * m₀ - (4 * i + 2) : ℕ) : ℤ) with hD
    have sh := fun (s' : ℤ) (hs' : 0 ≤ s') => dom_cutPt_shift h hm (s := s') hs'
    obtain ⟨e, he⟩ := UnitEdge.exists_traverses (hstep (ts - 1) (by omega))
    rw [show ts - 1 + 1 = ts by omega] at he
    -- the step `β (ts − 1) → β ts` is a step of the curve of `q*`
    have hrs : RouteStep P i k (qStar h) (β (ts - 1)) (β ts) := by
      by_cases hw : ts ≤ 4 * N
      · right; left
        set c' := (ts - 1) / 4 with hc'
        set l' := (ts - 1) % 4 with hl'
        have hc'N : c' < N := by omega
        refine ⟨(rv q c', rv q (c' + 1)), ?_, l', by omega, ?_, ?_⟩
        · show (rv q c', rv q (c' + 1)) ∈ q.zip q.tail
          refine Geometry.mem_zip_tail_iff.mpr ⟨c', by omega, ?_⟩
          rw [rv_eq (by omega), rv_eq (by omega)]
        · rw [hβw _ (by omega)]; unfold walkPt; rw [zero_add]
        · rw [hβw _ hw]
          by_cases h3 : l' < 3
          · unfold walkPt
            rw [zero_add, show ts / 4 = c' by omega, show ts % 4 = l' + 1 by omega]
          · rw [walkPt_of_mod (by omega), zero_add, show ts / 4 = c' + 1 by omega,
              show l' + 1 = 4 by omega, segPt_four]
      · right; right
        have hst := hstep (ts - 1) (by omega)
        rw [show ts - 1 + 1 = ts by omega] at hst
        refine ⟨hst, ?_, ?_⟩
        · by_cases h4 : ts - 1 = 4 * N
          · rw [h4, hβN]
            refine ⟨by rw [hlast], ?_, ?_⟩ <;> rw [hlast] <;>
              simp only [min_def, max_def] <;> split_ifs <;> rcases hσX.2 with e' | e' <;> omega
          · rw [hβt _ (by omega), show ts - 1 - 4 * N = 1 by omega]
            refine ⟨by rw [hlast], ?_, ?_⟩ <;> rw [hlast] <;>
              simp only [min_def, max_def] <;> split_ifs <;> rcases hσX.2 with e' | e' <;>
              rw [e'] <;> push_cast <;> omega
        · rw [hβt _ (by omega)]
          have : ts - 4 * N = 1 ∨ ts - 4 * N = 2 := by omega
          refine ⟨by rw [hlast], ?_, ?_⟩ <;> rw [hlast] <;>
            rcases this with e5 | e5 <;> rw [e5] <;>
            simp only [min_def, max_def] <;> split_ifs <;> rcases hσX.2 with e' | e' <;>
            rw [e'] <;> push_cast <;> omega
    have hRE := hadm.curve_edges _ _ hrs e he
    -- cut steps of both cuts around the contact
    have hu : h.cut.IsCutStep ((h.dominantCut hm).cutPt (s - 1)) (β ts) :=
      ⟨s - 1 + D, (sh (s - 1) (by omega)).symm, by
        rw [show s - 1 + D + 1 = s + D by ring, ← sh s (by omega), hzs]⟩
    have hv : h.cut.IsCutStep (β ts) ((h.dominantCut hm).cutPt (s + 1)) :=
      ⟨s + D, by rw [← sh s (by omega), hzs], by rw [sh (s + 1) (by omega)]; congr 1; ring⟩
    have hu' : (h.dominantCut hm).IsCutStep ((h.dominantCut hm).cutPt (s - 1)) (β ts) :=
      ⟨s - 1, rfl, by rw [show s - 1 + 1 = s by ring, hzs]⟩
    have hv' : (h.dominantCut hm).IsCutStep (β ts) ((h.dominantCut hm).cutPt (s + 1)) :=
      ⟨s, hzs, rfl⟩
    have hinj := h.claim32.1
    -- a cut edge of `c` at the contact is a cut edge of `c^{m₀}`
    have cutEdge_c : h.cut.isCutEdge e → False := by
      rintro ⟨k', hk'⟩
      have hzc : β ts = h.cut.cutPt (s + D) := by rw [← sh s (by omega), hzs]
      rcases he with ⟨ep, ez⟩ | ⟨ep, ez⟩ <;> rcases hk' with ⟨a1, a2⟩ | ⟨a1, a2⟩
      · have : k' + 1 = s + D := hinj (by rw [a2, ← ez, hzc])
        apply hp.1; rw [ep, ← a1, show k' = s - 1 + D by omega, ← sh (s - 1) (by omega)]
        exact ⟨_, rfl⟩
      · have : k' = s + D := hinj (by rw [a1, ← ez, hzc])
        apply hp.1; rw [ep, ← a2, show k' + 1 = s + 1 + D by omega, ← sh (s + 1) (by omega)]
        exact ⟨_, rfl⟩
      · have : k' = s + D := hinj (by rw [a1, ← ez, hzc])
        apply hp.1; rw [ep, ← a2, show k' + 1 = s + 1 + D by omega, ← sh (s + 1) (by omega)]
        exact ⟨_, rfl⟩
      · have : k' + 1 = s + D := hinj (by rw [a2, ← ez, hzc])
        apply hp.1; rw [ep, ← a1, show k' = s - 1 + D by omega, ← sh (s - 1) (by omega)]
        exact ⟨_, rfl⟩
    rcases hRE with hc | ⟨hlo, hhi⟩
    · exact cutEdge_c hc
    · by_cases hc : h.cut.isCutEdge e
      · exact cutEdge_c hc
      by_cases hd : (h.dominantCut hm).isCutEdge e
      · exact hp.1 ((h.dominantCut hm).onCut_of_cutEdge he hd).1
      have hbt : e.base = β ts ∨ e.tip = β ts := by
        rcases he with ⟨-, ez⟩ | ⟨-, ez⟩
        · exact Or.inr ez.symm
        · exact Or.inl ez.symm
      obtain ⟨⟨-, hlo'⟩, -⟩ := (h.cut.g1_12 (h.dominantCut hm) hu hv hu' hv').2.2 e hbt hc hd
      have hR := hlo'.mp hlo
      obtain ⟨f1, -, -⟩ := (h.dominantCut hm).flank_parity_of_offcut
        ((UnitEdge.traverses_comm _ _ _).mp he) hp.1
      unfold TwoEndedCut.RightCell at hR
      rw [f1, hp.2] at hR
      have hz : ∀ a : ZMod 2, a ≠ a + 1 := by decide
      exact hz _ hR
  rcases h.dominantCut_onCut hm hts2 with ⟨s, hs, hzs⟩ | hLb | hR
  · by_cases hs0 : s = 0
    · subst hs0
      rw [add_zero, embPt_tile P (by omega)] at hzs
      exact onL (by rw [← hzs]; exact ⟨rfl, le_rfl⟩)
    · exfalso
      refine arc (s : ℤ) (by omega) ?_
      rw [TwoEndedCut.cutPt_nat (by show s ≤ (h.domCore hm).len; rw [h.domCore_len hm]; omega)]
      show (h.domCore hm).pt s = _
      rw [h.domCore_pt hm hs]; exact hzs
  · exact onL ⟨hLb.1, hLb.2.le⟩
  · exfalso
    have hR' := (onOpenRay_vert_iff _ _ .positive).mp hR
    obtain ⟨hR1, hR2⟩ := hR'
    have hc1 : AxisSign.positive.coefficient = 1 := rfl
    rw [hc1] at hR2
    have hYm : Y = (scale4Midpoint (pathPos P k) (pathPos P (k + 1))).2 := rfl
    rw [← hYm] at hR2
    refine arc ((h.dominantCut hm).m + ((β ts).2 - Y)) (by omega) ?_
    rw [(h.dominantCut hm).cutPt_ray1 (by omega)]
    unfold TwoEndedCut.X1 TwoEndedCut.y1
    rw [e1]
    have hd1 : (h.dominantCut hm).d1.coefficient = 1 := rfl
    rw [hd1]
    refine Prod.ext ?_ ?_
    · exact hR1.symm
    · show Y + 1 * ((h.dominantCut hm).m + ((β ts).2 - Y) - (h.dominantCut hm).m) = (β ts).2
      ring

/-- Under DEG the dropped final vertex is a translated vertex, never `pos(P_{m₀})`
(Claim 3.6 (2)); hence `pos(P_{m₀}) ∈ r` gives `pos(P_{m₀}) ∈ r̂`. -/
theorem m0_mem_cutRoute_of_route (h : IsShield S P i j k) {m₀ : ℕ} (hm : IsDominant P i j k m₀)
    (hr : pathPos P m₀ ∈ route h) : pathPos P m₀ ∈ cutRoute h := by
  have hk := h.lt_len
  unfold cutRoute
  by_cases hd : FinalEdgeDeg P i j k (route h)
  · have hd' := hd
    obtain ⟨pre, a, b, hrt, -, n, hn1, hn2, hnab⟩ := hd'
    rw [normalize_of_deg hd, hrt, show pre ++ [a, b] = (pre ++ [a]) ++ [b] by simp,
      List.dropLast_concat]
    rw [hrt] at hr
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with hr | hr | hr
    · exact List.mem_append_left _ hr
    · rw [hr]; exact List.mem_append_right _ (List.mem_singleton_self _)
    · exfalso
      have hb : ∃ c, j + 1 ≤ c ∧ c ≤ k ∧
          b = Position.translate (backShift P i j) (pathPos P c) := by
        rcases Sym2.eq_iff.mp hnab with ⟨-, hb⟩ | ⟨-, hb⟩
        · exact ⟨n + 1, by omega, by omega, hb⟩
        · exact ⟨n, hn1, by omega, hb⟩
      obtain ⟨c, hc1, hc2, hbc⟩ := hb
      have e : Position.translate (fwdShift P i j) (pathPos P m₀) = pathPos P c := by
        rw [hr, hbc]; exact fwd_back _
      exact no_contact_m0 h hm c (by have := h.lt_ij; omega) hc2 e
  · rw [normalize_of_not hd]; exact hr

/-- **Row 35a, unconditional form** (prefix normal form `|P| = k + 2`, `P` producible,
`j < k`): the initial contact of `initial_contact` exists. -/
theorem initial_contact_of_shield (h : IsShield S P i j k) (hP : ProduciblePath S P)
    (hlen : P.nodes.length = k + 2) (hjk : j < k) {m₀ : ℕ} (hm : IsDominant P i j k m₀) :
    ∃ b a v₀, b < (cutRoute h).length ∧ a < b ∧ rv (cutRoute h) b = pathPos P m₀ ∧
      Contact h a v₀ ∧ (∀ v, Contact h a v → v = v₀) ∧
      ∀ a', a < a' → a' ≤ b → ∀ v, ¬Contact h a' v :=
  initial_contact_upto_b h hjk hm
    (m0_mem_cutRoute_of_route h hm (m0_mem_route h hP hlen hjk hm))

end Crossing

section Run

/-- Between the last contact `a` and `b`, every route edge is an original source bond
(`R_{a+1..b}` has no translated vertex, so no translated edge enters it). -/
theorem contact_step (h : IsShield S P i j k) {a b : ℕ} (hb : b < (cutRoute h).length)
    (hnc : ∀ a', a < a' → a' ≤ b → ∀ v, ¬Contact h a' v) {s : ℕ} (has : a ≤ s) (hsb : s < b) :
    ∃ n, i + 1 ≤ n ∧ n < k ∧
      ((rv (cutRoute h) s = pathPos P n ∧ rv (cutRoute h) (s + 1) = pathPos P (n + 1)) ∨
        (rv (cutRoute h) s = pathPos P (n + 1) ∧ rv (cutRoute h) (s + 1) = pathPos P n)) := by
  have hij := h.lt_ij
  obtain ⟨-, hch, hvert, -⟩ := cutRoute_facts h
  have he := List.isChain_iff_getElem.mp hch s (by omega)
  rw [← rv_eq (by omega), ← rv_eq (by omega)] at he
  have hm1 : rv (cutRoute h) s ∈ cutRoute h := by rw [rv_eq (by omega)]; exact List.getElem_mem _
  have hm2 : rv (cutRoute h) (s + 1) ∈ cutRoute h := by
    rw [rv_eq (by omega)]; exact List.getElem_mem _
  rcases bond_cases h he (hvert _ hm1).2 (hvert _ hm2).2 with ⟨n, h1, h2, hyx⟩ | ⟨n, h1, h2, hyx⟩
  · exact ⟨n, h1, h2, hyx⟩
  · exfalso
    obtain ⟨n', hn1, hn2, hx⟩ : ∃ n', j + 1 ≤ n' ∧ n' ≤ k ∧
        rv (cutRoute h) (s + 1) = Position.translate (backShift P i j) (pathPos P n') := by
      rcases hyx with ⟨-, hx⟩ | ⟨-, hx⟩
      · exact ⟨n + 1, by omega, by omega, hx⟩
      · exact ⟨n, h1, by omega, hx⟩
    exact hnc (s + 1) (by omega) (by omega) n' ⟨by omega, hn2, by rw [hx]; exact fwd_back _⟩

/-- **Claim 3.15 (mrw. 1839–1846): `R_{a..b}` is a run of `P` ending at `P_{m₀}`.**  Reading back
from `R_b = P_{m₀}`, the route vertices `R_{b−d}`, `d ≤ b − a`, are `P_{m₀−d}` for all `d`, or
`P_{m₀+d}` for all `d` (simplicity of `r̂` forbids turning back).  The paper's `u₀ < m₀` (first
alternative) is Claim 3.10 (row 29). -/
theorem contact_run (h : IsShield S P i j k) {a b m₀ : ℕ} (hb : b < (cutRoute h).length)
    (hab : a < b) (hrb : rv (cutRoute h) b = pathPos P m₀) (hm0 : m₀ ≤ k)
    (hnc : ∀ a', a < a' → a' ≤ b → ∀ v, ¬Contact h a' v) :
    (∀ d, d ≤ b - a → i + 1 ≤ m₀ - d ∧ d ≤ m₀ ∧ rv (cutRoute h) (b - d) = pathPos P (m₀ - d)) ∨
      ∀ d, d ≤ b - a → m₀ + d ≤ k ∧ rv (cutRoute h) (b - d) = pathPos P (m₀ + d) := by
  have hk := h.lt_len
  have hnd := (cutRoute_facts h).1
  have rvinj : ∀ s s', s < (cutRoute h).length → s' < (cutRoute h).length →
      rv (cutRoute h) s = rv (cutRoute h) s' → s = s' := fun s s' hs hs' e => by
    rw [rv_eq hs, rv_eq hs'] at e; exact hnd.getElem_inj_iff.mp e
  -- the predecessor of `P_c` on the run is `P_{c−1}` or `P_{c+1}`
  have pred : ∀ s, a ≤ s → s < b → ∀ c, c ≤ k → rv (cutRoute h) (s + 1) = pathPos P c →
      (i + 1 ≤ c - 1 ∧ 1 ≤ c ∧ rv (cutRoute h) s = pathPos P (c - 1)) ∨
        (c + 1 ≤ k ∧ rv (cutRoute h) s = pathPos P (c + 1)) := by
    intro s has hsb c hc e
    obtain ⟨n, h1, h2, hyx⟩ := contact_step h hb hnc has hsb
    rcases hyx with ⟨hy, hx⟩ | ⟨hy, hx⟩
    · have : c = n + 1 := pathPos_inj P (by omega) (by omega) (e.symm.trans hx)
      left; subst this; exact ⟨by omega, by omega, by rw [hy]; rfl⟩
    · have : c = n := pathPos_inj P (by omega) (by omega) (e.symm.trans hx)
      right; subst this; exact ⟨by omega, hy⟩
  have hb1 : rv (cutRoute h) (b - 1 + 1) = pathPos P m₀ := by
    rw [show b - 1 + 1 = b by omega]; exact hrb
  rcases pred (b - 1) (by omega) (by omega) m₀ hm0 hb1 with ⟨hc1, hc2, hdec⟩ | ⟨hc1, hinc⟩
  · left
    intro d
    induction d using Nat.strong_induction_on with
    | _ d ih =>
      intro hd
      rcases Nat.lt_or_ge d 2 with hd2 | hd2
      · rcases (by omega : d = 0 ∨ d = 1) with rfl | rfl
        · refine ⟨?_, by omega, by simpa using hrb⟩
          omega
        · exact ⟨hc1, hc2, hdec⟩
      · obtain ⟨-, i1, e1⟩ := ih (d - 1) (by omega) (by omega)
        obtain ⟨-, -, e2⟩ := ih (d - 2) (by omega) (by omega)
        rcases pred (b - d) (by omega) (by omega) (m₀ - (d - 1)) (by omega)
          (by rw [show b - d + 1 = b - (d - 1) by omega]; exact e1) with ⟨h1, h2, h3⟩ | ⟨-, h3⟩
        · exact ⟨by omega, by omega, by rw [h3]; congr 1; omega⟩
        · exfalso
          have := rvinj (b - d) (b - (d - 2)) (by omega) (by omega)
            (by rw [h3, e2]; congr 1; omega)
          omega
  · right
    intro d
    induction d using Nat.strong_induction_on with
    | _ d ih =>
      intro hd
      rcases Nat.lt_or_ge d 2 with hd2 | hd2
      · rcases (by omega : d = 0 ∨ d = 1) with rfl | rfl
        · exact ⟨by omega, by simpa using hrb⟩
        · exact ⟨hc1, hinc⟩
      · obtain ⟨i1, e1⟩ := ih (d - 1) (by omega) (by omega)
        obtain ⟨-, e2⟩ := ih (d - 2) (by omega) (by omega)
        rcases pred (b - d) (by omega) (by omega) (m₀ + (d - 1)) i1
          (by rw [show b - d + 1 = b - (d - 1) by omega]; exact e1) with ⟨-, -, h3⟩ | ⟨h1, h3⟩
        · exfalso
          have := rvinj (b - d) (b - (d - 2)) (by omega) (by omega)
            (by rw [h3, e2]; congr 1; omega)
          omega
        · exact ⟨by omega, by rw [h3]; congr 1; omega⟩

/-- **Claim 3.15 (mrw. 1839–1846), the run is forward.**  With Claim 3.10 (row 29,
`claim_3_10_cutRoute`), the run `R_{a..b}` of `contact_run` reads `P_{m₀−(b−a)..m₀}` forward:
`R_{b−d} = P_{m₀−d}` for `d ≤ b − a`.  The backward alternative would put `P_{m₀+1}` before
`P_{m₀}` on `r̂`, an inversion. -/
theorem contact_run_forward (h : IsShield S P i j k) {a b m₀ : ℕ} (hb : b < (cutRoute h).length)
    (hab : a < b) (hrb : rv (cutRoute h) b = pathPos P m₀) (hm0 : m₀ ≤ k) (hlo : i + 1 ≤ m₀)
    (hnc : ∀ a', a < a' → a' ≤ b → ∀ v, ¬Contact h a' v) :
    ∀ d, d ≤ b - a → i + 1 ≤ m₀ - d ∧ d ≤ m₀ ∧ rv (cutRoute h) (b - d) = pathPos P (m₀ - d) := by
  rcases contact_run h hb hab hrb hm0 hnc with hrun | hrun
  · exact hrun
  · exfalso
    obtain ⟨h1, e1⟩ := hrun 1 (by omega)
    have := claim_3_10_cutRoute h (a := b - 1) (b := b) (d := m₀ + 1) (e := m₀) (by omega) hb
      ⟨by omega, h1⟩ ⟨hlo, hm0⟩ (by rw [← rv_eq (by omega)]; exact e1)
      (by rw [← rv_eq hb]; exact hrb)
    omega

/-- **Row 35 — Claim 3.15, the proved part** (mrw. 1795–1902).  In the prefix normal form, for a
seed-anchored `P` with `j < k`, given row 33 and the clean branch of row 34 (`pos(R) = r̂`):
there are `u₀, v₀` with `i+1 ≤ u₀ ≤ k`, `j+1 ≤ v₀ ≤ k`, the typed seam
`P_{u₀} = P_{v₀} + P_jP_i` (Conclusion 2), the run `R_{a..b} = P_{u₀..m₀}` read in one direction
forward, `u₀ + (b − a) = m₀` (so `u₀ < m₀`; Claim 3.10 via `contact_run_forward`), and the tile-level Conclusion 4: along the run only `R_a + P_iP_j` is a
tile of `P_{i+1..k}`, namely `P_{v₀}`.  Open: `m₀ ≤ v₀`, Conclusion 3 (`⊆ C⁺`), and the
micro-curve form of Conclusion 4. -/
theorem claim315_partial (h : IsShield S P i j k) {parent : Node 2 (GluePort Label)}
    (hP : SeedAnchored S parent P) (hlen : P.nodes.length = k + 2) (hjk : j < k) {m₀ : ℕ}
    (hm : IsDominant P i j k m₀) (h33 : TranslatedRouteInD h)
    (hfull : cleanPrefix h = cutRoute h) :
    ∃ b a u₀ v₀, a < b ∧ b < (cutRoute h).length ∧ i + 1 ≤ u₀ ∧ u₀ ≤ k ∧ j + 1 ≤ v₀ ∧
      v₀ ≤ k ∧ rv (cutRoute h) a = pathPos P u₀ ∧ rv (cutRoute h) b = pathPos P m₀ ∧
      pathNode P u₀ = Node.translate (backShift P i j) (pathNode P v₀) ∧
      (∀ d, d ≤ b - a → rv (cutRoute h) (a + d) = pathPos P (u₀ + d)) ∧ u₀ + (b - a) = m₀ ∧
      Contact h a v₀ ∧ (∀ v, Contact h a v → v = v₀) ∧
      ∀ a', a < a' → a' ≤ b → ∀ v, ¬Contact h a' v := by
  have hk := h.lt_len
  obtain ⟨b, a, v₀, hb, hab, hrb, hc, huniq, hnc⟩ :=
    initial_contact_of_shield h ⟨parent, hP⟩ hlen hjk hm
  have hv := contact_ge_succ_j h hP h33 (by omega) hc
  have hmk := hm.eligible.hi
  have hlo := hm.eligible.lo
  have hrun := contact_run_forward h hb hab hrb hmk hlo hnc
  obtain ⟨h1, h2, e⟩ := hrun (b - a) le_rfl
  rw [show b - (b - a) = a by omega] at e
  refine ⟨b, a, m₀ - (b - a), v₀, hab, hb, h1, by omega, hv, hc.2.1, e, hrb,
    seam_typed h hfull (by omega) hc hv h1 (by omega) e, fun d hd => ?_, by omega, hc, huniq, hnc⟩
  obtain ⟨-, -, e'⟩ := hrun (b - a - d) (by omega)
  rw [show b - (b - a - d) = a + d by omega, show m₀ - (b - a - d) = m₀ - (b - a) + d by omega]
    at e'
  exact e'

end Run

section Micro

/-- `segPt` commutes with translation. -/
theorem segPt_translate (w A B : Position 2) (l : ℕ) :
    segPt (Position.translate w A) (Position.translate w B) l = segPt A B l + scale4Position w := by
  simp only [segPt, Position.translate, scale4Position, Pi.add_apply, Prod.mk_add_mk,
    Prod.mk.injEq]
  constructor <;> ring

theorem adjacent_translate (w : Position 2) {A B : Position 2} (h : Adjacent A B) :
    Adjacent (Position.translate w A) (Position.translate w B) := by
  obtain ⟨e, rfl⟩ := h
  exact ⟨e, by simp only [Position.translate]; exact add_left_comm _ _ _⟩

/-- Two unit bonds with a common interior micro point are the same bond. -/
theorem segPt_same_bond {A B C D : Position 2} (hAB : Adjacent A B) (hCD : Adjacent C D)
    {l l' : ℕ} (hl1 : 1 ≤ l) (hl : l < 4) (hl1' : 1 ≤ l') (hl' : l' < 4)
    (e : segPt A B l = segPt C D l') : (A = C ∧ B = D ∧ l = l') ∨ (A = D ∧ B = C) := by
  have h1 := segPt_meet hAB hCD hl hl' e
  have e' : segPt B A (4 - l) = segPt D C (4 - l') := by
    rw [segPt_rev A B (by omega), segPt_rev C D (by omega),
      show 4 - (4 - l) = l by omega, show 4 - (4 - l') = l' by omega]
    exact e
  have h2 := segPt_meet hAB.symm hCD.symm (by omega) (by omega) e'
  have hne : A ≠ B := by
    rintro rfl
    rcases adjacent_coords hAB with ⟨h0, -⟩ | ⟨h0, -⟩ | ⟨-, h0⟩ | ⟨-, h0⟩ <;> omega
  rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
  · exact Or.inl ⟨rfl, rfl, segPt_index_inj hCD e⟩
  · exact absurd rfl hne
  · exact absurd rfl hne
  · exact Or.inr ⟨rfl, rfl⟩

/-- The micro point `t` of `E[P]` as a point of bond `⌊t/4⌋`. -/
theorem embPt_div (P : TypedPath 2 S.glue.interactionLaw) {t : ℕ}
    (ht : t / 4 + 1 < P.nodes.length) :
    embPt P t = segPt (pathPos P (t / 4)) (pathPos P (t / 4 + 1)) (t % 4) := by
  have := embPt_bond P ht (l := t % 4) (by omega)
  rwa [Nat.div_add_mod] at this

/-- **Micro contacts of the translated run with `E[P]` between the glues `i` and `k`.**
Let `i+1 ≤ u ≤ m ≤ k`, and suppose no tile `P_n`, `u < n ≤ m`, is translated onto a tile of
`P_{i+1..k}` (`hnc`) and `P_u + P_iP_j ≠ P_{i+1}` (`hnot`).  If the micro point `t ∈ [4u, 4m]`
of `E[P] + P_iP_j` equals the micro point `s ∈ [4i+2, 4k+2]` of `E[P]`, then either it is the
tile `P_u + P_iP_j = P_{s/4}` (`t = 4u`), or (exit) `P_u + P_iP_j = P_k`,
`P_{u+1} + P_iP_j = P_{k+1}` and the point is on the exit half bond `(4k, 4k+2]`. -/
theorem trans_core_contact (hk : k + 1 < P.nodes.length) {u m : ℕ} (hu : i + 1 ≤ u)
    (hum : u ≤ m) (hmk : m ≤ k)
    (hnc : ∀ n v, u < n → n ≤ m → i + 1 ≤ v → v ≤ k →
      Position.translate (fwdShift P i j) (pathPos P n) ≠ pathPos P v)
    (hnot : Position.translate (fwdShift P i j) (pathPos P u) ≠ pathPos P (i + 1))
    {t s : ℕ} (ht1 : 4 * u ≤ t) (ht2 : t ≤ 4 * m) (hs1 : 4 * i + 2 ≤ s) (hs2 : s ≤ 4 * k + 2)
    (e : embPt P t + scale4Position (fwdShift P i j) = embPt P s) :
    (t = 4 * u ∧ s % 4 = 0 ∧ i + 1 ≤ s / 4 ∧ s / 4 ≤ k ∧
      Position.translate (fwdShift P i j) (pathPos P u) = pathPos P (s / 4)) ∨
    (u < m ∧ Position.translate (fwdShift P i j) (pathPos P u) = pathPos P k ∧
      Position.translate (fwdShift P i j) (pathPos P (u + 1)) = pathPos P (k + 1) ∧
      4 * k < s ∧ t = 4 * u + (s - 4 * k)) := by
  set w := fwdShift P i j with hw
  have hs := embPt_div P (t := s) (by omega)
  have hCD := pathPos_adjacent P (a := s / 4) (by omega)
  rcases eq_or_lt_of_le ht2 with htm | htm
  · -- the last tile `P_m + w`
    subst htm
    have e2 : segPt (pathPos P (s / 4)) (pathPos P (s / 4 + 1)) (s % 4) =
        scale4Position (Position.translate w (pathPos P m)) := by
      rw [← hs, ← e, embPt_tile P (by omega)]
      simp only [scale4Position, Position.translate, Pi.add_apply, Prod.mk_add_mk, Prod.mk.injEq]
      constructor <;> ring
    obtain ⟨hl0, hx0, hx1⟩ := segPt_tile hCD (by omega) e2
    have hP' : pathPos P (s / 4) = Position.translate w (pathPos P m) := position2_ext hx0 hx1
    rcases eq_or_lt_of_le hum with rfl | hlt
    · exact Or.inl ⟨rfl, hl0, by omega, by omega, hP'.symm⟩
    · exact absurd hP'.symm (hnc m (s / 4) hlt le_rfl (by omega) (by omega))
  · have hc : t / 4 + 1 < P.nodes.length := by omega
    have ht := embPt_div P hc
    have hAB := adjacent_translate w (pathPos_adjacent P hc)
    have e1 : segPt (Position.translate w (pathPos P (t / 4)))
        (Position.translate w (pathPos P (t / 4 + 1))) (t % 4) =
        segPt (pathPos P (s / 4)) (pathPos P (s / 4 + 1)) (s % 4) := by
      rw [segPt_translate, ← ht, e, hs]
    rcases Nat.eq_zero_or_pos (t % 4) with hl0 | hl0
    · rw [hl0, segPt_zero] at e1
      obtain ⟨hl0', hx0, hx1⟩ := segPt_tile hCD (by omega) e1.symm
      have hP' : pathPos P (s / 4) = Position.translate w (pathPos P (t / 4)) :=
        position2_ext hx0 hx1
      rcases eq_or_lt_of_le (show u ≤ t / 4 by omega) with hu' | hlt
      · left
        refine ⟨by omega, hl0', by omega, by omega, ?_⟩
        rw [hu', hP']
      · exact absurd hP'.symm (hnc (t / 4) (s / 4) hlt (by omega) (by omega) (by omega))
    · rcases Nat.eq_zero_or_pos (s % 4) with hs0 | hs0
      · rw [hs0, segPt_zero] at e1
        exact absurd e1 (segPt_interior_ne hAB hl0 (by omega) _)
      rcases segPt_same_bond hAB hCD hl0 (by omega) hs0 (by omega) e1 with
        ⟨hA, hB, hll⟩ | ⟨hA, hB⟩
      · -- same orientation: `P_{c+1} + w = P_{c'+1}` forces `c' = k`
        by_cases hck : s / 4 + 1 ≤ k
        · exact absurd hB (hnc (t / 4 + 1) (s / 4 + 1) (by omega) (by omega) (by omega) hck)
        have hsk : s / 4 = k := by omega
        rw [hsk] at hA hB
        rcases eq_or_lt_of_le (show u ≤ t / 4 by omega) with hu' | hlt
        · right
          rw [← hu'] at hA hB
          exact ⟨by omega, hA, hB, by omega, by omega⟩
        · exact absurd hA (hnc (t / 4) k hlt (by omega) (by omega) le_rfl)
      · -- opposite orientation: `P_{c+1} + w = P_{c'}` forces `c' = i`
        by_cases hci : i + 1 ≤ s / 4
        · exact absurd hB (hnc (t / 4 + 1) (s / 4) (by omega) (by omega) hci (by omega))
        have hsi : s / 4 = i := by omega
        rw [hsi] at hA
        rcases eq_or_lt_of_le (show u ≤ t / 4 by omega) with hu' | hlt
        · rw [← hu'] at hA; exact absurd hA hnot
        · exact absurd hA (hnc (t / 4) (i + 1) hlt (by omega) le_rfl (by omega))

/-- **The translated run misses the open north ray `l^k`** (mrw. 1890–1895): this is the shield
condition `clear` (Definition 7(3)) translated by `P_iP_j`. -/
theorem trans_misses_north (h : IsShield S P i j k) {u m t : ℕ} (hu : i + 1 ≤ u) (hmk : m ≤ k)
    (ht1 : 4 * u ≤ t) (ht2 : t ≤ 4 * m) :
    ¬OnOpenRay (glueMid P k) north (embPt P t + scale4Position (fwdShift P i j)) := by
  have hk := h.lt_len
  have hik := h.lt_ik
  intro hray
  set a := (t - 1) / 4
  have ha : a + 1 < P.nodes.length := by omega
  have e := embPt_bond P ha (l := t - 4 * a) (by omega)
  rw [show 4 * a + (t - 4 * a) = t by omega] at e
  have hhit : SegmentHits (pathPos P a, pathPos P (a + 1)) (embPt P t) :=
    (segmentHits_iff (pathPos_adjacent P ha) _).mpr ⟨t - 4 * a, by omega, e⟩
  refine h.clear a (by omega) (by omega) (embPt P t) ?_ hhit
  rw [onOpenRay_north_iff] at hray ⊢
  obtain ⟨h1, h2⟩ := hray
  simp only [shieldBase, fwdShift, scale4Position, Prod.fst_add, Prod.snd_add, Pi.sub_apply]
    at h1 h2 ⊢
  constructor <;> linarith

/-- **The open south ray `l^i` is strictly left of `d`** (used for Claim 3.15, Conclusion 4).
Walk from `pos(P_i)` (strictly left of `d`, Claim 3.12) along bond `i` to `l^i(0)` and down
`l^i`: no point is on `d` (bond `i` is before glue `j` on `P`; `l^i` meets no bond of `P`
(visibility of glue `i`), is off the column of `l^j` (`x_i < x_j`), and does not meet `l^k`
(else `l^k` would pass through `l^i(0)`, a point of bond `i`)), so the side parity is constant. -/
theorem ray_i_strictLeft_cutD (h : IsShield S P i j k) (hP : ProduciblePath S P) {x : Point}
    (hx : OnOpenRay (glueMid P i) south x) : h.cutD.StrictLeft x := by
  have hk := h.lt_len
  have hij := h.lt_ij
  have hjk := h.le_jk
  have hv := h.vector_east
  obtain ⟨-, hx1, hy1⟩ := (gluePoints_east_iff P i).mp h.east_i
  obtain ⟨-, hxj1, hyj1⟩ := (gluePoints_east_iff P j).mp h.east_j
  have hgm : glueMid P i = (4 * pathPos P i 0 + 2, 4 * pathPos P i 1) := by
    simp only [glueMid, scale4Midpoint, hx1, hy1, Prod.mk.injEq]; constructor <;> ring
  have hgj : (glueMid P j).1 = 4 * pathPos P j 0 + 2 := by
    simp only [glueMid, scale4Midpoint, hxj1]; ring
  rw [onOpenRay_south_iff, hgm] at hx
  obtain ⟨hxa, hxb⟩ := hx
  have hbi : ∀ n, n ≤ 4 → embPt P (4 * i + n) = (4 * pathPos P i 0 + n, 4 * pathPos P i 1) := by
    intro n hn
    rw [embPt_bond P (by omega) hn]
    simp only [segPt, hx1, hy1, Prod.mk.injEq]; constructor <;> ring
  have hadj := pathPos_adjacent P (a := i) (by omega)
  have hobs : ∀ a, a + 1 < P.nodes.length → (pathPos P a, pathPos P (a + 1)) ∈ obstacles S P :=
    fun a ha => pathObstacles_subset S P (bond_mem P ha)
  have Winj : ∀ t t', t ≤ 4 * (k + 1) → t' ≤ 4 * (k + 1) → embPt P t = embPt P t' → t = t' :=
    fun t t' ht ht' e => (e4_micro (positionPath P)).2.2.2 t t'
      (by rw [positionPath_length]; omega) (by rw [positionPath_length]; omega) e
  -- a core point of `d` is a point of a bond of `P` (index `≥ j`)
  have core_hits : ∀ s, 4 * j + 2 ≤ s → s ≤ 4 * k + 2 →
      SegmentHits (pathPos P ((s - 1) / 4), pathPos P ((s - 1) / 4 + 1)) (embPt P s) := by
    intro s h1 h2
    have e := embPt_bond P (c := (s - 1) / 4) (by omega) (l := s - 4 * ((s - 1) / 4)) (by omega)
    rw [show 4 * ((s - 1) / 4) + (s - 4 * ((s - 1) / 4)) = s by omega] at e
    exact (segmentHits_iff (pathPos_adjacent P (by omega)) _).mpr ⟨_, by omega, e⟩
  set N := (4 * pathPos P i 1 - x.2).toNat with hN
  let β : ℕ → Point := fun n =>
    if n ≤ 2 then embPt P (4 * i + n) else (4 * pathPos P i 0 + 2, 4 * pathPos P i 1 + 2 - n)
  have hβlo : ∀ n, n ≤ 2 → β n = (4 * pathPos P i 0 + n, 4 * pathPos P i 1) := by
    intro n hn; simp only [β, if_pos hn]; exact hbi n (by omega)
  have hβhi : ∀ n, 3 ≤ n → β n = (4 * pathPos P i 0 + 2, 4 * pathPos P i 1 + 2 - n) := by
    intro n hn; simp only [β, if_neg (show ¬n ≤ 2 by omega)]
  have hβx : β (N + 2) = x := by
    rw [hβhi _ (by omega)]
    ext
    · simp only; omega
    · simp only; push_cast; omega
  have hstep : ∀ n < N + 2, UnitStep (β n) (β (n + 1)) := by
    intro n hn
    rcases (by omega : n + 1 ≤ 2 ∨ n = 2 ∨ 3 ≤ n) with h1 | rfl | h1
    · rw [hβlo n (by omega), hβlo (n + 1) h1]
      dsimp only [UnitStep]; push_cast; omega
    · rw [hβlo 2 le_rfl, hβhi 3 le_rfl]
      dsimp only [UnitStep]; push_cast; omega
    · rw [hβhi n h1, hβhi (n + 1) (by omega)]
      dsimp only [UnitStep]; push_cast; omega
  have hoff : ∀ n ≤ N + 2, ¬h.cutD.OnCut (β n) := by
    intro n hn hon
    rcases glueCut_onCut hon with ⟨s, h1, h2, he⟩ | hr | hr
    · change embPt P s = β n at he
      rcases Nat.lt_or_ge n 3 with h3 | h3
      · have e' : embPt P s = embPt P (4 * i + n) := by
          rw [he]; simp only [β, if_pos (show n ≤ 2 by omega)]
        have := Winj s (4 * i + n) (by omega) (by omega) e'
        omega
      · refine h.vis_i.2 _ (hobs _ (by omega)) (embPt P s) ?_ (core_hits s h1 h2)
        have hgm' : scale4Midpoint (pathPos P i) (pathPos P (i + 1)) =
            (4 * pathPos P i 0 + 2, 4 * pathPos P i 1) := hgm
        rw [onOpenRay_south_iff, hgm', he, hβhi n h3]
        constructor
        · rfl
        · simp only; push_cast; omega
    · rw [positionPath_vertexAt P (by omega), positionPath_vertexAt P (by omega)] at hr
      have hr' := ((onOpenRay_south_iff _ _).mp hr).1
      change (β n).1 = (glueMid P j).1 at hr'
      rw [hgj] at hr'
      rcases Nat.lt_or_ge n 3 with h3 | h3
      · rw [hβlo n (by omega)] at hr'; simp only at hr'; omega
      · rw [hβhi n h3] at hr'; simp only at hr'; omega
    · rw [positionPath_vertexAt P (by omega), positionPath_vertexAt P hk] at hr
      rcases Nat.lt_or_ge n 3 with h3 | h3
      · refine h.vis_k.2 _ (hobs i (by omega)) (β n) hr ?_
        rw [hβlo n (by omega), ← hbi n (by omega)]
        have e := embPt_bond P (c := i) (by omega) (l := n) (by omega)
        exact (segmentHits_iff hadj _).mpr ⟨n, by omega, e⟩
      · have hr2 := (onOpenRay_north_iff _ _).mp hr
        rw [hβhi n h3] at hr2
        obtain ⟨r1, r2⟩ := hr2
        simp only at r1 r2
        refine h.vis_k.2 _ (hobs i (by omega)) (glueMid P i) ?_ (hits_mid hadj)
        rw [onOpenRay_north_iff, hgm]
        constructor
        · simp only; omega
        · simp only; push_cast at r2; omega
  have hw := h.cutD.pointParity_walk β (N + 2) hstep hoff
  have h0 : β 0 = scale4Position (pathPos P i) := by
    simp only [β, if_pos (show (0 : ℕ) ≤ 2 by omega), add_zero]
    exact embPt_tile P (by omega)
  have hl := ((h.claim312 hP).2 i hij.le).2
  refine ⟨?_, ?_⟩
  · rw [← hβx]; exact hoff _ le_rfl
  · rw [← hβx, hw (N + 2) le_rfl, h0]; exact hl

/-- **The translated run misses the open south ray `l^i`**, given row 33: its micro points are
micro points of `E[r̂] + P_iP_j ⊆ D`, and `l^i` is strictly left of `d`. -/
theorem run_misses_south (h : IsShield S P i j k) (hP : ProduciblePath S P)
    (h33 : TranslatedRouteInD h) {a b u m : ℕ} (hb : b < (cutRoute h).length)
    (hbam : u + (b - a) = m) (hab : a ≤ b) (hmk : m ≤ k)
    (hrun : ∀ d, d ≤ b - a → rv (cutRoute h) (a + d) = pathPos P (u + d))
    {t : ℕ} (ht1 : 4 * u ≤ t) (ht2 : t ≤ 4 * m) :
    ¬OnOpenRay (glueMid P i) south (embPt P t + scale4Position (fwdShift P i j)) := by
  have hk := h.lt_len
  have hij := h.lt_ij
  intro hray
  obtain ⟨-, hx1, hy1⟩ := (gluePoints_east_iff P i).mp h.east_i
  have hcol := ((onOpenRay_south_iff _ _).mp hray).1
  simp only [glueMid, scale4Midpoint, hx1, Prod.fst_add, scale4Position] at hcol
  -- the point is interior to a bond: `t mod 4 ≠ 0`, so `t < 4m`
  have hc : t / 4 + 1 < P.nodes.length := by omega
  have ht := embPt_div P hc
  have hcol' := hcol
  rw [ht] at hcol'
  have hl : t % 4 ≠ 0 := by
    intro h0
    rw [h0, segPt_zero] at hcol'
    simp only [scale4Position] at hcol'
    omega
  have htm : t / 4 < m := by omega
  set c := t / 4 - u
  have hd1 := hrun c (by omega)
  have hd2 := hrun (c + 1) (by omega)
  rw [show u + c = t / 4 by omega] at hd1
  rw [show u + (c + 1) = t / 4 + 1 by omega, ← add_assoc] at hd2
  have hlen : a + c + 1 < (cutRoute h).length := by omega
  have hemb : EmbPt (translatedRoute P i j (cutRoute h))
      (embPt P t + scale4Position (fwdShift P i j)) := by
    right
    refine ⟨(Position.translate (fwdShift P i j) (pathPos P (t / 4)),
      Position.translate (fwdShift P i j) (pathPos P (t / 4 + 1))), ?_, t % 4, by omega, ?_⟩
    · rw [List.mem_iff_getElem]
      refine ⟨a + c, by simp [translatedRoute]; omega, ?_⟩
      simp only [translatedRoute, List.getElem_zip, List.getElem_tail, List.getElem_map]
      rw [← rv_eq (by omega), ← rv_eq hlen, hd1, hd2]
    · rw [segPt_translate, ← ht]
  have hD := h33.pts _ hemb
  exact not_closedRight_of_strictLeft h.cutD (ray_i_strictLeft_cutD h hP hray) hD

/-- The tile facts of the run data (`claim315_partial`): `P_u + P_iP_j = P_{v₀}`, no later tile
of the run is translated onto `P_{i+1..k}`, and `P_u + P_iP_j ≠ P_{i+1}`. -/
theorem run_facts (h : IsShield S P i j k) {a b u m v₀ : ℕ}
    (hbam : u + (b - a) = m) (hab : a ≤ b)
    (hrun : ∀ d, d ≤ b - a → rv (cutRoute h) (a + d) = pathPos P (u + d))
    (hc : Contact h a v₀) (hv : j + 1 ≤ v₀)
    (hnc : ∀ a', a < a' → a' ≤ b → ∀ v, ¬Contact h a' v) :
    Position.translate (fwdShift P i j) (pathPos P u) = pathPos P v₀ ∧
      (∀ n v, u < n → n ≤ m → i + 1 ≤ v → v ≤ k →
        Position.translate (fwdShift P i j) (pathPos P n) ≠ pathPos P v) ∧
      Position.translate (fwdShift P i j) (pathPos P u) ≠ pathPos P (i + 1) := by
  have hk := h.lt_len
  have hij := h.lt_ij
  have hjk := h.le_jk
  have hcu : Position.translate (fwdShift P i j) (pathPos P u) = pathPos P v₀ := by
    have e0 := hrun 0 (Nat.zero_le _)
    simp only [add_zero] at e0
    have := hc.2.2
    rwa [e0] at this
  refine ⟨hcu, ?_, ?_⟩
  · intro n v h1 h2 h3 h4 e
    apply hnc (a + (n - u)) (by omega) (by omega) v
    refine ⟨h3, h4, ?_⟩
    rw [hrun (n - u) (by omega), show u + (n - u) = n by omega]
    exact e
  · rw [hcu]
    intro e
    have := pathPos_inj P (by have := hc.2.1; omega) (by omega) e
    omega

/-- **Claim 3.15, Conclusion 1: `m₀ ≤ v₀`** (mrw. 1875–1902).  If `m₀ ≤ j`, then
`v₀ ≥ j + 1 > m₀`.  If `m₀ > j` and `v₀ < m₀`, then `P_{v₀}` is strictly left of `c^{m₀}`
(Claim 3.11 split, `split_minus`) and `P_{m₀} + P_iP_j` is strictly right (Claim 3.9), while the
translated run `E[P_{u..m₀}] + P_iP_j` joining them never meets `c^{m₀}`: not `L_{m₀}` (Claim 3.8),
not `E[P_{m₀..k}]` and the exit half bond (`trans_core_contact`: a contact would be `P_{v₀}` with
`v₀ ≥ m₀`), not `l^k` (`trans_misses_north`). -/
theorem m0_le_v0 (h : IsShield S P i j k) (hP : ProduciblePath S P)
    (hlen : P.nodes.length = k + 2) {m₀ : ℕ} (hm : IsDominant P i j k m₀) {a b u v₀ : ℕ}
    (hu : i + 1 ≤ u) (hbam : u + (b - a) = m₀) (hab : a < b)
    (hrun : ∀ d, d ≤ b - a → rv (cutRoute h) (a + d) = pathPos P (u + d))
    (hc : Contact h a v₀) (hv : j + 1 ≤ v₀)
    (hnc : ∀ a', a < a' → a' ≤ b → ∀ v, ¬Contact h a' v) : m₀ ≤ v₀ := by
  have hk := h.lt_len
  have hij := h.lt_ij
  have hmk := hm.eligible.hi
  by_cases hmj : m₀ ≤ j
  · omega
  push_neg at hmj
  by_contra hlt
  push_neg at hlt
  obtain ⟨hcu, hnc', hnot⟩ := run_facts h hbam hab.le hrun hc hv hnc
  set κ := h.dominantCut hm with hκ
  have hL : κ.StrictLeft (scale4Position (pathPos P v₀)) :=
    ((h.split_minus hP hlen hm) v₀ (by omega) hlt.le).2 hlt
  have h38 := (h.claim38 hP hlen hm hmj).2
  have hWlen : MicroPath.len (microWalk (positionPath P)) = 4 * (k + 1) := by
    unfold MicroPath.len; rw [microWalk_length, positionPath_length]; omega
  set N := 4 * (m₀ - u) with hN
  let β : ℕ → Point := fun n => embPt P (4 * u + n) + scale4Position (fwdShift P i j)
  have hstep : ∀ n < N, UnitStep (β n) (β (n + 1)) := by
    intro n hn
    have := (microWalk (positionPath P)).pt_unitStep (n := 4 * u + n) (by rw [hWlen]; omega)
    simp only [β, embPt]
    rw [show 4 * u + (n + 1) = 4 * u + n + 1 by omega]
    revert this
    generalize MicroPath.pt (microWalk (positionPath P)) (4 * u + n) = p
    generalize MicroPath.pt (microWalk (positionPath P)) (4 * u + n + 1) = q
    intro hpq
    unfold UnitStep at hpq ⊢
    simp only [Prod.fst_add, Prod.snd_add]
    omega
  have hoff : ∀ n ≤ N, ¬κ.OnCut (β n) := by
    intro n hn hon
    rcases h.dominantCut_onCut hm hon with ⟨t, ht, he⟩ | ⟨r1, r2⟩ | hr
    · rcases trans_core_contact hk hu (by omega) hmk hnc' hnot (t := 4 * u + n) (s := 4 * m₀ + t)
        (by omega) (by omega) (by omega) (by omega) he.symm with
        ⟨-, -, h1, h2, hA⟩ | ⟨-, hA, -, -, -⟩
      · have := pathPos_inj P (by omega) (by omega) (hcu.symm.trans hA)
        omega
      · have := pathPos_inj P (by omega) (by omega) (hcu.symm.trans hA)
        omega
    · have hmem : embPt P (4 * u + n) ∈ domRayShift P i j m₀ (-1) := by
        simp only [β, Prod.fst_add, Prod.snd_add, scale4Position, fwdShift, Pi.sub_apply]
          at r1 r2
        refine ⟨?_, ?_⟩ <;> push_cast <;> linarith
      have e := h38 (4 * u + n) (by omega) (by omega) hmem
      simp only [β, e, Prod.snd_add, scale4Position, fwdShift, Pi.sub_apply] at r2
      linarith
    · exact trans_misses_north h hu hmk (t := 4 * u + n) (by omega) (by omega) hr
  have hw := κ.pointParity_walk β N hstep hoff N le_rfl
  have h0 : β 0 = scale4Position (pathPos P v₀) := by
    simp only [β, add_zero]
    rw [embPt_tile P (by omega), ← hcu]
    simp only [scale4Position, Position.translate, Pi.add_apply, Prod.mk_add_mk, Prod.mk.injEq]
    constructor <;> ring
  have hNpt : β N ∈ domRayShift P i j m₀ 1 := by
    simp only [β]
    rw [show 4 * u + N = 4 * m₀ by omega, embPt_tile P (by omega)]
    simp only [domRayShift, scale4Position, fwdShift, Pi.sub_apply, Prod.fst_add, Prod.snd_add,
      Set.mem_ofPred_eq]
    constructor <;> push_cast <;> linarith
  have hR : κ.StrictRight (β N) := by
    rcases (h.claim39 hm 1 one_pos hNpt).2 with hon | hr
    · exact absurd hon (hoff N le_rfl)
    · exact hr
  have e1 := hR.2
  rw [hw, h0, hL.2] at e1
  have e2 := congrArg (fun z => z - κ.leftValue) e1
  simp at e2

/-- **`L_{m₀}` is strictly left of `d` when `m₀ ≤ j`** (mrw. 1897–1902): walk down from
`pos(P_{m₀})` (strictly left, Claim 3.12); `L_{m₀}` meets `E[P_{j..k}]` nowhere (Claim 3.6 and the
exit bond is off the tile columns) and lies on a tile column, off `l^j` and `l^k`. -/
theorem domRay_strictLeft_cutD (h : IsShield S P i j k) (hP : ProduciblePath S P) {m₀ : ℕ}
    (hm : IsDominant P i j k m₀) (hmj : m₀ ≤ j) {x : Point} (hx : x ∈ domRay P m₀) :
    h.cutD.StrictLeft x := by
  have hk := h.lt_len
  have hij := h.lt_ij
  have hjk := h.le_jk
  have hlo := hm.eligible.lo
  obtain ⟨hx1, hx2⟩ := hx
  obtain ⟨-, hxj1, -⟩ := (gluePoints_east_iff P j).mp h.east_j
  have hkc := h.mid_k_col
  have Winj : ∀ t t', t ≤ 4 * (k + 1) → t' ≤ 4 * (k + 1) → embPt P t = embPt P t' → t = t' :=
    fun t t' ht ht' e => (e4_micro (positionPath P)).2.2.2 t t'
      (by rw [positionPath_length]; omega) (by rw [positionPath_length]; omega) e
  set N := (4 * pathPos P m₀ 1 - x.2).toNat with hN
  let β : ℕ → Point := fun n => (4 * pathPos P m₀ 0, 4 * pathPos P m₀ 1 - n)
  have hβx : β N = x := by
    ext
    · simp only [β]; omega
    · simp only [β]; omega
  have hstep : ∀ n < N, UnitStep (β n) (β (n + 1)) := by
    intro n _
    simp only [β]
    dsimp only [UnitStep]; push_cast; omega
  have hoff : ∀ n ≤ N, ¬h.cutD.OnCut (β n) := by
    intro n _ hon
    rcases glueCut_onCut hon with ⟨s, h1, h2, he⟩ | hr | hr
    · change embPt P s = β n at he
      by_cases hsk : s ≤ 4 * k
      · have hmem : embPt P s ∈ domRay P m₀ := by
          rw [he]; exact ⟨rfl, by simp only [β]; omega⟩
        have e := (h.claim36 hm).1 s (by omega) hsk hmem
        rw [← embPt_tile P (by omega)] at e
        have := Winj s (4 * m₀) (by omega) (by omega) e
        omega
      · exact h.embPt_k_col (by omega) h2 (pathPos P m₀ 0) (by rw [he])
    · rw [positionPath_vertexAt P (by omega), positionPath_vertexAt P (by omega)] at hr
      have hr' := ((onOpenRay_south_iff _ _).mp hr).1
      simp only [β, scale4Midpoint, hxj1] at hr'
      omega
    · rw [positionPath_vertexAt P (by omega), positionPath_vertexAt P hk] at hr
      have hr' := ((onOpenRay_north_iff _ _).mp hr).1
      simp only [β, scale4Midpoint] at hr'
      omega
  have hw := h.cutD.pointParity_walk β N hstep hoff N le_rfl
  have h0 : β 0 = scale4Position (pathPos P m₀) := by
    simp only [β, scale4Position, Nat.cast_zero, sub_zero]
  have hl := ((h.claim312 hP).2 m₀ hmj).2
  refine ⟨?_, ?_⟩
  · rw [← hβx]; exact hoff _ le_rfl
  · rw [← hβx, hw, h0]; exact hl

/-- A micro point of the translated run is a micro point of `E[r̂] + P_iP_j`. -/
theorem run_embPt (h : IsShield S P i j k) {a b u m : ℕ} (hb : b < (cutRoute h).length)
    (hbam : u + (b - a) = m) (hab : a < b) (hmk : m ≤ k)
    (hrun : ∀ d, d ≤ b - a → rv (cutRoute h) (a + d) = pathPos P (u + d))
    {t : ℕ} (ht1 : 4 * u ≤ t) (ht2 : t ≤ 4 * m) :
    EmbPt (translatedRoute P i j (cutRoute h)) (embPt P t + scale4Position (fwdShift P i j)) := by
  have hk := h.lt_len
  obtain ⟨c, l, hc1, hc2, hl, htc⟩ : ∃ c l, u ≤ c ∧ c < m ∧ l ≤ 4 ∧ t = 4 * c + l := by
    by_cases htm : t < 4 * m
    · exact ⟨t / 4, t % 4, by omega, by omega, by omega, by omega⟩
    · exact ⟨m - 1, 4, by omega, by omega, le_rfl, by omega⟩
  have e := embPt_bond P (c := c) (by omega) (l := l) hl
  rw [← htc] at e
  have hd1 := hrun (c - u) (by omega)
  have hd2 := hrun (c - u + 1) (by omega)
  rw [show u + (c - u) = c by omega] at hd1
  rw [show u + (c - u + 1) = c + 1 by omega, ← add_assoc] at hd2
  have hlen : a + (c - u) + 1 < (cutRoute h).length := by omega
  right
  refine ⟨(Position.translate (fwdShift P i j) (pathPos P c),
    Position.translate (fwdShift P i j) (pathPos P (c + 1))), ?_, l, hl, ?_⟩
  · rw [List.mem_iff_getElem]
    refine ⟨a + (c - u), by simp [translatedRoute]; omega, ?_⟩
    simp only [translatedRoute, List.getElem_zip, List.getElem_tail, List.getElem_map]
    rw [← rv_eq (by omega), ← rv_eq hlen, hd1, hd2]
  · rw [segPt_translate, ← e]

/-- **The translated run meets `L_{m₀}` only at `pos(P_{m₀})`** (mrw. 1877–1902): for `m₀ > j`
by Claim 3.8; for `m₀ ≤ j` it does not meet `L_{m₀}` at all (row 33 puts it in `D`, and `L_{m₀}`
is strictly left of `d`). -/
theorem run_domRay (h : IsShield S P i j k) (hP : ProduciblePath S P)
    (hlen : P.nodes.length = k + 2) {m₀ : ℕ} (hm : IsDominant P i j k m₀)
    (h33 : TranslatedRouteInD h) {a b u : ℕ} (hb : b < (cutRoute h).length) (hu : i + 1 ≤ u)
    (hbam : u + (b - a) = m₀) (hab : a < b)
    (hrun : ∀ d, d ≤ b - a → rv (cutRoute h) (a + d) = pathPos P (u + d))
    {t : ℕ} (ht1 : 4 * u ≤ t) (ht2 : t ≤ 4 * m₀)
    (hx : embPt P t + scale4Position (fwdShift P i j) ∈ domRay P m₀) :
    embPt P t + scale4Position (fwdShift P i j) = scale4Position (pathPos P m₀) := by
  have hk := h.lt_len
  have hmk := hm.eligible.hi
  by_cases hmj : j < m₀
  · obtain ⟨r1, r2⟩ := hx
    have hmem : embPt P t ∈ domRayShift P i j m₀ (-1) := by
      simp only [Prod.fst_add, Prod.snd_add, scale4Position, fwdShift, Pi.sub_apply] at r1 r2
      refine ⟨?_, ?_⟩ <;> push_cast <;> linarith
    have e := (h.claim38 hP hlen hm hmj).2 t (by omega) (by omega) hmem
    rw [e]
    simp only [scale4Position, fwdShift, Pi.sub_apply, Prod.mk_add_mk, Prod.mk.injEq]
    constructor <;> ring
  · push_neg at hmj
    exfalso
    exact not_closedRight_of_strictLeft h.cutD (domRay_strictLeft_cutD h hP hm hmj hx)
      (h33.pts _ (run_embPt h hb hbam hab hmk hrun ht1 ht2))

end Micro

section Claim315

/-- **Row 35 — Claim 3.15** (mrw. 1795–1902), in the prefix normal form, for a seed-anchored `P`
with `j < k`, given row 33 (`h33`) and the clean branch of row 34 (`hfull : pos(R) = r̂`).
There are route indices `a < b` and path indices `u₀, v₀` with
* Conclusion 1: `i + 1 ≤ u₀ < m₀ ≤ v₀ ≤ k`;
* Conclusion 2 (typed): `P_{u₀} = P_{v₀} + P_jP_i`, so `pos(P_{v₀}) − pos(P_{u₀}) = P_iP_j`;
* the run `R_{a..b} = P_{u₀..m₀}` (`r̂_{a+d} = pos(P_{u₀+d})`, `R_b = P_{m₀}`);
* the contact data of 35a (`a` the last route contact, `v₀` unique, none in `(a, b]`);
* Conclusion 4 at micro level, in the form consumed by the induction (H4 or SC-H4′): either every
  micro point of `E[P_{u₀..m₀}] + P_iP_j` on `c` or on `g₀` is `pos(P_{v₀})` (ordinary), or
  `v₀ = k`, `P_{u₀+1} + P_iP_j = P_{k+1}` and all those contacts lie on the closed exit half bond
  `[P_k, l^k(0)]` (special). -/
theorem claim315 (h : IsShield S P i j k) {parent : Node 2 (GluePort Label)}
    (hP : SeedAnchored S parent P) (hlen : P.nodes.length = k + 2) (hjk : j < k) {m₀ : ℕ}
    (hm : IsDominant P i j k m₀) (h33 : TranslatedRouteInD h)
    (hfull : cleanPrefix h = cutRoute h) :
    ∃ b a u₀ v₀, a < b ∧ b < (cutRoute h).length ∧ i + 1 ≤ u₀ ∧ u₀ < m₀ ∧ m₀ ≤ v₀ ∧ v₀ ≤ k ∧
      (∀ d, d ≤ b - a → rv (cutRoute h) (a + d) = pathPos P (u₀ + d)) ∧ u₀ + (b - a) = m₀ ∧
      pathPos P v₀ - pathPos P u₀ = pathPos P j - pathPos P i ∧
      pathNode P u₀ = Node.translate (backShift P i j) (pathNode P v₀) ∧
      Contact h a v₀ ∧ (∀ v, Contact h a v → v = v₀) ∧
      (∀ a', a < a' → a' ≤ b → ∀ v, ¬Contact h a' v) ∧
      (((∀ t, 4 * u₀ ≤ t → t ≤ 4 * m₀ →
            h.cut.OnCut (embPt P t + scale4Position (fwdShift P i j)) →
            embPt P t + scale4Position (fwdShift P i j) = scale4Position (pathPos P v₀)) ∧
          ∀ t, 4 * u₀ ≤ t → t ≤ 4 * m₀ →
            InitBoundaryPoint P k m₀ (embPt P t + scale4Position (fwdShift P i j)) →
            embPt P t + scale4Position (fwdShift P i j) = scale4Position (pathPos P v₀)) ∨
        (v₀ = k ∧
          Position.translate (fwdShift P i j) (pathPos P (u₀ + 1)) = pathPos P (k + 1) ∧
          (∀ t, 4 * u₀ ≤ t → t ≤ 4 * m₀ →
            h.cut.OnCut (embPt P t + scale4Position (fwdShift P i j)) →
            ExitHalf P k (embPt P t + scale4Position (fwdShift P i j))) ∧
          ∀ t, 4 * u₀ ≤ t → t ≤ 4 * m₀ →
            InitBoundaryPoint P k m₀ (embPt P t + scale4Position (fwdShift P i j)) →
            ExitHalf P k (embPt P t + scale4Position (fwdShift P i j)))) := by
  have hk := h.lt_len
  have hij := h.lt_ij
  have hP' : ProduciblePath S P := ⟨parent, hP⟩
  obtain ⟨b, a, u₀, v₀, hab, hb, hu1, huk, hv, hvk, hra, hrb, hseam, hrun, hbam, hc, huniq, hnc⟩ :=
    claim315_partial h hP hlen hjk hm h33 hfull
  have hmk := hm.eligible.hi
  have hlo := hm.eligible.lo
  have hmv := m0_le_v0 h hP' hlen hm hu1 hbam hab hrun hc hv hnc
  obtain ⟨hcu, hnc', hnot⟩ := run_facts h hbam hab.le hrun hc hv hnc
  set w := fwdShift P i j with hw
  have hX0 : embPt P (4 * u₀) + scale4Position w = scale4Position (pathPos P v₀) := by
    rw [embPt_tile P (by omega), ← hcu]
    simp only [scale4Position, Position.translate, Pi.add_apply, Prod.mk_add_mk, Prod.mk.injEq]
    constructor <;> ring
  -- a contact with `E[P]` between the glues `i` and `k`
  have key : ∀ t, 4 * u₀ ≤ t → t ≤ 4 * m₀ → ∀ s, 4 * i + 2 ≤ s → s ≤ 4 * k + 2 →
      embPt P s = embPt P t + scale4Position w →
      embPt P t + scale4Position w = scale4Position (pathPos P v₀) ∨
        (v₀ = k ∧ Position.translate w (pathPos P (u₀ + 1)) = pathPos P (k + 1) ∧
          ExitHalf P k (embPt P t + scale4Position w)) := by
    intro t ht1 ht2 s hs1 hs2 he
    rcases trans_core_contact hk hu1 (by omega) hmk hnc' hnot ht1 ht2 hs1 hs2 he.symm with
      ⟨rfl, -, -, -, -⟩ | ⟨-, hA, hB, hsk, -⟩
    · exact Or.inl hX0
    · have hvk' : v₀ = k := pathPos_inj P (by omega) (by omega) (hcu.symm.trans hA)
      exact Or.inr ⟨hvk', hB, s, by omega, hs2, he⟩
  have cutc : ∀ t, 4 * u₀ ≤ t → t ≤ 4 * m₀ →
      h.cut.OnCut (embPt P t + scale4Position w) →
      embPt P t + scale4Position w = scale4Position (pathPos P v₀) ∨
        (v₀ = k ∧ Position.translate w (pathPos P (u₀ + 1)) = pathPos P (k + 1) ∧
          ExitHalf P k (embPt P t + scale4Position w)) := by
    intro t ht1 ht2 hon
    rcases glueCut_onCut hon with ⟨s, h1, h2, he⟩ | hr | hr
    · exact key t ht1 ht2 s h1 h2 he
    · exfalso
      rw [positionPath_vertexAt P (by omega), positionPath_vertexAt P (by omega)] at hr
      exact run_misses_south h hP' h33 hb hbam hab.le hmk hrun ht1 ht2 hr
    · exfalso
      rw [positionPath_vertexAt P (by omega), positionPath_vertexAt P hk] at hr
      exact trans_misses_north h hu1 hmk ht1 ht2 hr
  have bdry : ∀ t, 4 * u₀ ≤ t → t ≤ 4 * m₀ →
      InitBoundaryPoint P k m₀ (embPt P t + scale4Position w) →
      embPt P t + scale4Position w = scale4Position (pathPos P v₀) ∨
        (v₀ = k ∧ Position.translate w (pathPos P (u₀ + 1)) = pathPos P (k + 1) ∧
          ExitHalf P k (embPt P t + scale4Position w)) := by
    intro t ht1 ht2 hx
    rcases hx with hL | ⟨s, h1, h2, he⟩ | hr
    · have e := run_domRay h hP' hlen hm h33 hb hu1 hbam hab hrun ht1 ht2 hL
      exact key t ht1 ht2 (4 * m₀) (by omega) (by omega) (by rw [e, embPt_tile P (by omega)])
    · exact key t ht1 ht2 s (by omega) h2 he
    · exact absurd hr (trans_misses_north h hu1 hmk ht1 ht2)
  have hshift : pathPos P v₀ - pathPos P u₀ = pathPos P j - pathPos P i := by
    rw [← hcu]
    funext c
    simp only [hw, Position.translate, fwdShift, Pi.add_apply, Pi.sub_apply]
    ring
  refine ⟨b, a, u₀, v₀, hab, hb, hu1, by omega, hmv, hvk, hrun, hbam, hshift, hseam, hc, huniq,
    hnc, ?_⟩
  by_cases hsp : v₀ = k ∧ Position.translate w (pathPos P (u₀ + 1)) = pathPos P (k + 1)
  · right
    have hex : ExitHalf P k (scale4Position (pathPos P v₀)) :=
      ⟨4 * k, le_rfl, by omega, by rw [embPt_tile P (by omega), hsp.1]⟩
    refine ⟨hsp.1, hsp.2, fun t ht1 ht2 hon => ?_, fun t ht1 ht2 hx => ?_⟩
    · rcases cutc t ht1 ht2 hon with e | ⟨-, -, hE⟩
      · rw [e]; exact hex
      · exact hE
    · rcases bdry t ht1 ht2 hx with e | ⟨-, -, hE⟩
      · rw [e]; exact hex
      · exact hE
  · left
    refine ⟨fun t ht1 ht2 hon => ?_, fun t ht1 ht2 hx => ?_⟩
    · rcases cutc t ht1 ht2 hon with e | ⟨h1, h2, -⟩
      · exact e
      · exact absurd ⟨h1, h2⟩ hsp
    · rcases bdry t ht1 ht2 hx with e | ⟨h1, h2, -⟩
      · exact e
      · exact absurd ⟨h1, h2⟩ hsp

end Claim315

end Init

end MRW20

end Tile



end

-- source: Tile.MRW20.Confinement
section

namespace Tile

namespace MRW20

open Geometry Geometry.Planar ATAM ATAM.Paths

variable {Label : Type*} [DecidableEq Label]

/-- A south ray whose column is west of the start column of a south/north cut and which avoids
the cut lies strictly left of it (G1.18-cal with `d = south`). -/
theorem south_strictLeft (κ : TwoEndedCut) (hd0 : κ.d0 = .negative)
    (hd1 : κ.d1 = .positive) {x : Point} (hX : x.1 < κ.X0)
    (hoff : ∀ r : ℕ, ¬κ.OnCut (x.1, x.2 - r)) : κ.StrictLeft x := by
  have hc : AxisSign.negative.coefficient = -1 := rfl
  have hoff' : ∀ n : ℕ, 1 ≤ n →
      ¬κ.OnCut (x.1, x.2 + 1 + AxisSign.negative.coefficient * (n : ℤ)) := by
    intro n hn
    have e : ((x.1, x.2 + 1 + AxisSign.negative.coefficient * (n : ℤ)) : Point) =
        (x.1, x.2 - ((n - 1 : ℕ) : ℤ)) :=
      Prod.ext rfl (by simp only [hc]; push_cast [Nat.cast_sub hn]; ring)
    rw [e]; exact hoff (n - 1)
  have hcal := κ.g1_18_cal (x.1, x.2 + 1) .negative (Or.inl hd0.symm) 1 (Or.inr rfl)
    (fun n => (x.1, x.2 + 1 + AxisSign.negative.coefficient * (n : ℤ))) (fun _ => rfl)
    hoff' 1 le_rfl
  have hx : ((x.1, x.2 + 1 + AxisSign.negative.coefficient * ((1 : ℕ) : ℤ)) : Point) = x :=
    Prod.ext rfl (by simp only [hc]; push_cast; ring)
  simp only at hcal
  rw [hx] at hcal
  refine hcal.2.1.mpr ?_
  have hF : κ.farCount .negative (x.1, x.2 + 1).1 = 0 := by
    unfold TwoEndedCut.farCount
    rw [TwoEndedCut.ind_false _ (fun h => by have := h.2; dsimp only at this; omega),
      TwoEndedCut.ind_false _ (fun h => by have := h.1; rw [hd1] at this; cases this)]
    rfl
  rw [hF, (κ.g1_7.2.2.2.1) ⟨hd0, hd1⟩]

section Arith

variable {law : Model.InteractionLaw (GluePort Label)}

theorem shiftPt_add (P : TypedPath 2 law) (i j : ℕ) (p q : ℤ) :
    shiftPt P i j (p + q) = shiftPt P i j p + shiftPt P i j q := by
  refine Prod.ext ?_ ?_ <;> simp only [shiftPt, Prod.fst_add, Prod.snd_add] <;> ring

/-- `pos(P_b) + q·P_iP_j = pos(P_c)`, read on coordinates. -/
theorem transEq_iff (P : TypedPath 2 law) (i j b c : ℕ) (q : ℤ) :
    pathPos P b + q • (pathPos P j - pathPos P i) = pathPos P c ↔
      pathPos P b 0 + q * (pathPos P j 0 - pathPos P i 0) = pathPos P c 0 ∧
        pathPos P b 1 + q * (pathPos P j 1 - pathPos P i 1) = pathPos P c 1 := by
  constructor
  · intro e
    have e0 := congrFun e 0
    have e1 := congrFun e 1
    simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul] at e0 e1
    exact ⟨e0, e1⟩
  · rintro ⟨e0, e1⟩
    funext d
    fin_cases d
    · simpa using e0
    · simpa using e1

/-- Micro-point form of a translate equation. -/
theorem transEq_of_scale4 (P : TypedPath 2 law) (i j b c : ℕ) (q : ℤ)
    (e : scale4Position (pathPos P b) + shiftPt P i j q = scale4Position (pathPos P c)) :
    pathPos P b + q • (pathPos P j - pathPos P i) = pathPos P c := by
  rw [transEq_iff]
  have e0 := congrArg Prod.fst e
  have e1 := congrArg Prod.snd e
  simp only [scale4Position, shiftPt, Prod.fst_add, Prod.snd_add] at e0 e1
  constructor <;> linarith

/-- A micro point of `E[P]` at a tile point has index `≡ 0 (mod 4)`. -/
theorem embPt_tile_index (P : TypedPath 2 law) {τ : ℕ} (hτ : τ < 4 * (P.nodes.length - 1))
    {p : Point} (hp : 4 ∣ p.1 ∧ 4 ∣ p.2) (e : embPt P τ = p) : τ % 4 = 0 := by
  have hq : τ / 4 + 1 < P.nodes.length := by omega
  have eb := embPt_bond P hq (l := τ % 4) (by omega)
  rw [Nat.div_add_mod] at eb
  rw [eb] at e
  subst e
  obtain ⟨⟨c0, h0⟩, ⟨c1, h1⟩⟩ := hp
  rcases segPt_cases (pathPos_adjacent P hq) with ⟨-, -, eq⟩ | ⟨-, -, eq⟩ | ⟨-, -, eq⟩ |
      ⟨-, -, eq⟩ <;> rw [eq] at h0 h1 <;> dsimp only at h0 h1 <;> omega

/-- **Shared bond.** Two non-tile micro points of `E[P]`, one translated by `q·P_iP_j`, coincide
only if the two bonds coincide (in the same or the opposite orientation). -/
theorem embPt_overlap (P : TypedPath 2 law) (i j : ℕ) (q : ℤ) {b c l l' : ℕ}
    (hb : b + 1 < P.nodes.length) (hc : c + 1 < P.nodes.length) (hl : 1 ≤ l ∧ l ≤ 3)
    (hl' : 1 ≤ l' ∧ l' ≤ 3)
    (e : embPt P (4 * b + l) + shiftPt P i j q = embPt P (4 * c + l')) :
    (pathPos P b + q • (pathPos P j - pathPos P i) = pathPos P c ∧
        pathPos P (b + 1) + q • (pathPos P j - pathPos P i) = pathPos P (c + 1) ∧ l = l') ∨
      (pathPos P b + q • (pathPos P j - pathPos P i) = pathPos P (c + 1) ∧
        pathPos P (b + 1) + q • (pathPos P j - pathPos P i) = pathPos P c ∧ l + l' = 4) := by
  rw [embPt_bond P hb (by omega), embPt_bond P hc (by omega)] at e
  simp only [transEq_iff]
  have e0 := congrArg Prod.fst e
  have e1 := congrArg Prod.snd e
  simp only [shiftPt, Prod.fst_add, Prod.snd_add] at e0 e1
  generalize q * (pathPos P j 0 - pathPos P i 0) = Q0 at *
  generalize q * (pathPos P j 1 - pathPos P i 1) = Q1 at *
  rcases segPt_cases (pathPos_adjacent P hb) with ⟨a0, a1, ea⟩ | ⟨a0, a1, ea⟩ | ⟨a0, a1, ea⟩ |
      ⟨a0, a1, ea⟩ <;>
    rcases segPt_cases (pathPos_adjacent P hc) with ⟨c0, c1, ec⟩ | ⟨c0, c1, ec⟩ |
      ⟨c0, c1, ec⟩ | ⟨c0, c1, ec⟩ <;>
    rw [ea, ec] at e0 e1 <;> dsimp only at e0 e1 <;> omega

end Arith

section Confine

variable {S : System 2 Label} {P : TypedPath 2 S.glue.interactionLaw} {i j k m₀ u m v s : ℕ}
  {a : ℤ} {f : ℤ → Point}

/-- Points of `f` other than its end are off `h_n` (H2, H3, H4). -/
theorem OrdinaryState.f_off_side {h : IsShield S P i j k} (hst : OrdinaryState h m₀ u m v s a f)
    {z : ℤ} (hz : z < 0) : ¬(h.sideCut hst).OnCut (f z) := by
  have hk := h.lt_len
  have hlo := hst.contact.lo
  have hum := hst.contact.um
  have hmv := hst.contact.mv
  have hvk := hst.contact.hi
  have hon2 : ¬h.cut.OnCut (f z) := fun hon => by
    have := (hst.inC z hz.le).2.mp hon; omega
  intro hs
  rcases h.sideCut_onCut hst hs with ⟨z', hz', e⟩ | ⟨t', h1, h2, e⟩ | ⟨t', h1, h2, e⟩ | ⟨r, hr, e⟩
  · have := (hst.sep 1 le_rfl).1 z' z hz' hz.le
    rw [Nat.cast_one] at this
    exact this e.symm
  · have hx := hst.contact.bdry_once _ ⟨t', h1, h2, e⟩ (Or.inl ⟨z, hz.le, rfl⟩)
    have hPv : h.cut.OnCut (scale4Position (pathPos P v)) := by
      rw [← embPt_tile P (by omega)]; exact h.onCut_embPt (by omega) (by omega)
    exact hon2 (by rw [hx]; exact hPv)
  · exact hon2 (e ▸ h.onCut_embPt (by omega) (by omega))
  · exact hon2 (e ▸ ⟨_, rfl⟩)

/-- **Row 36d/36f**: `f` without its end is strictly left of `h_n` (its south tail is west of
the tail of `f + w`). -/
theorem OrdinaryState.f_strictLeft {h : IsShield S P i j k}
    (hst : OrdinaryState h m₀ u m v s a f) {z : ℤ} (hz : z < 0) :
    (h.sideCut hst).StrictLeft (f z) := by
  have hv := h.vector_east
  have hcut := hst.shape.cutoff_nonpos
  set σ := h.sideCut hst
  have hX0 : σ.X0 = (f a).1 + 4 * (pathPos P j 0 - pathPos P i 0) := by
    unfold TwoEndedCut.X0
    rw [h.sideCut_pt hst (Nat.zero_le _), sideFn_R1 (Nat.zero_le _)]
    simp [shiftPt]
  have htail : ∀ r : ℕ, σ.StrictLeft (f (a - 1 - r)) := by
    intro r
    refine south_strictLeft σ rfl rfl ?_ ?_
    · rw [show a - 1 - (r : ℤ) = a - ((1 + r : ℕ) : ℤ) by push_cast; ring,
        hst.shape.tail_pt, hX0]
      dsimp only
      omega
    · intro r'
      have e : (((f (a - 1 - r)).1, (f (a - 1 - r)).2 - r') : Point) =
          f (a - ((1 + r + r' : ℕ) : ℤ)) := by
        rw [show a - 1 - (r : ℤ) = a - ((1 + r : ℕ) : ℤ) by push_cast; ring,
          hst.shape.tail_pt, hst.shape.tail_pt]
        refine Prod.ext rfl ?_
        dsimp only; push_cast; ring
      rw [e]
      exact hst.f_off_side (by omega)
  rcases le_or_gt z (a - 1) with hza | hza
  · have := htail (a - 1 - z).toNat
    rwa [show a - 1 - ((a - 1 - z).toNat : ℤ) = z by omega] at this
  · set n : ℕ := (z - (a - 1)).toNat with hn
    have hstep : ∀ r < n, UnitStep (f (a - 1 + r)) (f (a - 1 + (r + 1 : ℕ))) := by
      intro r hr
      have := hst.shape.step (a - 1 + r) (by omega)
      rwa [show a - 1 + ((r + 1 : ℕ) : ℤ) = a - 1 + r + 1 by push_cast; ring]
    have hpar := σ.pointParity_walk (fun r => f (a - 1 + r)) n hstep
      (fun r hr => hst.f_off_side (by omega)) n le_rfl
    simp only [Nat.cast_zero, add_zero] at hpar
    have h0 := htail 0
    simp only [Nat.cast_zero, sub_zero] at h0
    rw [show a - 1 + (n : ℤ) = z by omega] at hpar
    exact ⟨hst.f_off_side hz, by rw [hpar]; exact h0.2⟩

/-- `f ∩ H_n ⊆ {f 0}`, and `f 0 = P_m ∈ H_n` only if `v ≤ m`. -/
theorem OrdinaryState.f_closedRight {h : IsShield S P i j k} (hm : IsDominant P i j k m₀)
    (hst : OrdinaryState h m₀ u m v s a f) {z : ℤ} (hz : z ≤ 0)
    (hR : (h.sideCut hst).ClosedRight (f z)) : z = 0 ∧ v ≤ m := by
  have hk := h.lt_len
  have hlo := hst.contact.lo
  have hum := hst.contact.um
  have hmv := hst.contact.mv
  have hvk := hst.contact.hi
  rcases eq_or_lt_of_le hz with rfl | hz
  · rw [hst.f0] at hR
    have := ((h.side_facts hm hst).2 (4 * m) (by omega) (by omega)).mp hR
    exact ⟨rfl, by omega⟩
  · exact absurd hR (not_closedRight_of_strictLeft _ (hst.f_strictLeft hz))

/-- For `q ≥ 2`, `f + q·w` is strictly right of `h_n` (it avoids `h_n` by H3, and its south
tail is east of the tail of `f + w`). -/
theorem OrdinaryState.fq_strictRight {h : IsShield S P i j k}
    (hst : OrdinaryState h m₀ u m v s a f) {q : ℕ} (hq : 2 ≤ q) {z : ℤ} (hz : z ≤ 0) :
    (h.sideCut hst).StrictRight (f z + shiftPt P i j q) := by
  have hv := h.vector_east
  have hk := h.lt_len
  have hlo := hst.contact.lo
  have hum := hst.contact.um
  have hmv := hst.contact.mv
  have hvk := hst.contact.hi
  have hcut := hst.shape.cutoff_nonpos
  set σ := h.sideCut hst
  have hsplit : shiftPt P i j q = shiftPt P i j ((q - 1 : ℕ) : ℤ) + shiftPt P i j 1 := by
    rw [← shiftPt_add]; congr 1; push_cast [Nat.cast_sub (by omega : 1 ≤ q)]; ring
  have hoff : ∀ z, z ≤ 0 → ¬σ.OnCut (f z + shiftPt P i j q) := by
    intro z hz hs
    have sep1 := (hst.sep (q - 1) (by omega)).1
    have sep2 := (hst.sep (q - 1) (by omega)).2 z hz
    have sep3 := (hst.sep q (by omega)).2 z hz
    rcases h.sideCut_onCut hst hs with ⟨z', hz', e⟩ | ⟨t', h1, h2, e⟩ | ⟨t', h1, h2, e⟩ |
        ⟨r, hr, e⟩
    · rw [hsplit, ← add_assoc] at e
      exact sep1 z z' hz hz' (add_right_cancel e)
    · rw [hsplit, ← add_assoc] at e
      exact sep2 (add_right_cancel e ▸ h.onCut_embPt (by omega) (by omega))
    · exact sep3 (e ▸ h.onCut_embPt (by omega) (by omega))
    · exact sep3 (e ▸ ⟨_, rfl⟩)
  have hX0 : σ.X0 = (f a).1 + 4 * (pathPos P j 0 - pathPos P i 0) := by
    unfold TwoEndedCut.X0
    rw [h.sideCut_pt hst (Nat.zero_le _), sideFn_R1 (Nat.zero_le _)]
    simp [shiftPt]
  have htail : ∀ r : ℕ, σ.StrictRight (f (a - r) + shiftPt P i j q) := by
    intro r
    refine south_strictRight σ rfl rfl ?_ ?_
    · rw [hX0, hst.shape.tail_pt]
      simp only [Prod.fst_add, shiftPt]
      have : (pathPos P j 0 - pathPos P i 0) ≤ (q : ℤ) * (pathPos P j 0 - pathPos P i 0) := by
        have : (1 : ℤ) ≤ q := by exact_mod_cast (by omega : 1 ≤ q)
        nlinarith
      linarith
    · intro r'
      have e : (((f (a - r) + shiftPt P i j q).1, (f (a - r) + shiftPt P i j q).2 - r') : Point) =
          f (a - ((r + r' : ℕ) : ℤ)) + shiftPt P i j q := by
        rw [hst.shape.tail_pt r, hst.shape.tail_pt (r + r')]
        refine Prod.ext ?_ ?_
        · simp
        · simp only [Prod.snd_add]; push_cast; ring
      rw [e]
      exact hoff _ (by omega)
  rcases le_or_gt z a with hza | hza
  · have := htail (a - z).toNat
    rwa [show a - ((a - z).toNat : ℤ) = z by omega] at this
  · set n : ℕ := (z - a).toNat with hn
    have hstep : ∀ r < n, UnitStep (f (a + r) + shiftPt P i j q)
        (f (a + (r + 1 : ℕ)) + shiftPt P i j q) := by
      intro r hr
      apply unitStep_add
      have := hst.shape.step (a + r) (by omega)
      rwa [show a + ((r + 1 : ℕ) : ℤ) = a + r + 1 by push_cast; ring]
    have hpar := σ.pointParity_walk (fun r => f (a + r) + shiftPt P i j q) n hstep
      (fun r hr => hoff _ (by omega)) n le_rfl
    simp only [Nat.cast_zero, add_zero] at hpar
    have h0 := htail 0
    simp only [Nat.cast_zero, sub_zero] at h0
    rw [show a + (n : ℤ) = z by omega] at hpar
    exact ⟨hoff z hz, by rw [hpar]; exact h0.2⟩

/-- **Row 36f, contact step.**  Under confinement of the translate `q − 1`, a point
`τ ∈ (4a, 4m]` of `E[P_{a..m}] + q·w` (`q ≥ 2`) on `h_n` forces the exit half-edge geometry
`P_a + q·w = P_k`, `P_{a+1} + q·w = P_{k+1}` and `τ ≤ 4a + 2`. -/
theorem OrdinaryState.contact_step {h : IsShield S P i j k} (hm : IsDominant P i j k m₀)
    (hst : OrdinaryState h m₀ u m v s a f) {b t m' : ℕ} (hext : ExtremalContact P i j k u m b t m')
    {q : ℕ} (hq : 2 ≤ q) (hprev : Confined h hst b (q - 1)) {τ : ℕ} (h1 : 4 * b < τ)
    (h2 : τ ≤ 4 * m) (hon : (h.sideCut hst).OnCut (embPt P τ + shiftPt P i j q)) :
    (pathPos P b + (q : ℤ) • (pathPos P j - pathPos P i) = pathPos P k ∧
      pathPos P (b + 1) + (q : ℤ) • (pathPos P j - pathPos P i) = pathPos P (k + 1)) ∧
      τ ≤ 4 * b + 2 := by
  have hk := h.lt_len
  have hlo := hst.contact.lo
  have hum := hst.contact.um
  have hmv := hst.contact.mv
  have hvk := hst.contact.hi
  have hub := hext.cand.1
  have hbm := hext.cand.2.1
  -- maximality: no contact `(b', q')` with `b' > b`
  have hmax : ∀ b' q' c : ℕ, b < b' → b' ≤ m → 1 ≤ q' → i + 1 ≤ c → c ≤ k →
      pathPos P b' + (q' : ℤ) • (pathPos P j - pathPos P i) = pathPos P c → False := by
    intro b' q' c hb' hb'm hq' hc1 hc2 e
    rcases hext.max b' q' c ⟨by omega, hb'm, hq', hc1, hc2, e⟩ with h | ⟨h, -⟩ <;> omega
  have hsplit : shiftPt P i j q = shiftPt P i j ((q - 1 : ℕ) : ℤ) + shiftPt P i j 1 := by
    rw [← shiftPt_add]; congr 1; push_cast [Nat.cast_sub (by omega : 1 ≤ q)]; ring
  have hlen : 4 * m < 4 * (P.nodes.length - 1) := by omega
  -- a point of the translate `q − 1` equal to `P_m = P_v` gives a contact `(τ/4, q − 1)`
  have hPm : embPt P τ + shiftPt P i j ((q - 1 : ℕ) : ℤ) = scale4Position (pathPos P m) →
      False := by
    intro e
    have hτ : τ % 4 = 0 := by
      have e' : embPt P τ = scale4Position (pathPos P m) - shiftPt P i j ((q - 1 : ℕ) : ℤ) := by
        rw [← e]; simp
      refine embPt_tile_index P (by omega) ?_ e'
      simp only [scale4Position, shiftPt, Prod.fst_sub, Prod.snd_sub]
      exact ⟨by rw [← mul_sub]; exact dvd_mul_right _ _, by rw [← mul_sub]; exact dvd_mul_right _ _⟩
    have eb : embPt P τ = scale4Position (pathPos P (τ / 4)) := by
      rw [← embPt_tile P (by omega)]; congr 1; omega
    rw [eb] at e
    exact hmax (τ / 4) (q - 1) m (by omega) (by omega) (by omega) (by omega) (by omega)
      (transEq_of_scale4 P i j _ _ _ e)
  rcases h.sideCut_onCut hst hon with ⟨z, hz, e⟩ | ⟨t', h1', h2', e⟩ | ⟨t', h1', h2', e⟩ |
      ⟨r, hr, e⟩
  · -- on `f + w`: the translate `q − 1` meets `f`
    rw [hsplit, ← add_assoc] at e
    have e' := add_right_cancel e
    have hR := hprev τ (by omega) h2
    rw [e'] at hR
    obtain ⟨rfl, hvm⟩ := hst.f_closedRight hm hz hR
    rw [hst.shape.endpoint] at e'
    exact (hPm e').elim
  · -- on `E[P_{u..m}] + w`: the translate `q − 1` meets `E[P_{u..m}]`
    rw [hsplit, ← add_assoc] at e
    have e' := add_right_cancel e
    have hR := hprev τ (by omega) h2
    rw [e'] at hR
    have ht' := ((h.side_facts hm hst).2 t' (by omega) (by omega)).mp hR
    have : t' = 4 * m := by omega
    rw [this, embPt_tile P (by omega)] at e'
    exact (hPm e').elim
  · -- on `E[P_{v..k}] ∪ [P_k, l^k(0)]`: shared tile or shared bond
    by_cases hτ : τ % 4 = 0
    · have eb : embPt P τ = scale4Position (pathPos P (τ / 4)) := by
        rw [← embPt_tile P (by omega)]; congr 1; omega
      rw [eb] at e
      have ht' : t' % 4 = 0 := by
        refine embPt_tile_index P (by omega) ?_ e.symm
        simp only [scale4Position, shiftPt, Prod.fst_add, Prod.snd_add]
        exact ⟨by rw [← mul_add]; exact dvd_mul_right _ _,
          by rw [← mul_add]; exact dvd_mul_right _ _⟩
      have ec : embPt P t' = scale4Position (pathPos P (t' / 4)) := by
        rw [← embPt_tile P (by omega)]; congr 1; omega
      rw [ec] at e
      exact (hmax (τ / 4) q (t' / 4) (by omega) (by omega) (by omega) (by omega) (by omega)
        (transEq_of_scale4 P i j _ _ _ e)).elim
    · by_cases ht' : t' % 4 = 0
      · exfalso
        have ec : embPt P t' = scale4Position (pathPos P (t' / 4)) := by
          rw [← embPt_tile P (by omega)]; congr 1; omega
        rw [ec] at e
        have e' : embPt P τ = scale4Position (pathPos P (t' / 4)) - shiftPt P i j q := by
          rw [← e]; simp
        refine hτ (embPt_tile_index P (by omega) ?_ e')
        simp only [scale4Position, shiftPt, Prod.fst_sub, Prod.snd_sub]
        exact ⟨by rw [← mul_sub]; exact dvd_mul_right _ _, by rw [← mul_sub]; exact dvd_mul_right _ _⟩
      · have eτ : τ = 4 * (τ / 4) + τ % 4 := (Nat.div_add_mod τ 4).symm
        have et : t' = 4 * (t' / 4) + t' % 4 := (Nat.div_add_mod t' 4).symm
        rw [eτ, et] at e
        rcases embPt_overlap P i j q (b := τ / 4) (c := t' / 4) (by omega) (by omega)
            ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ e with ⟨e1, e2, hl⟩ | ⟨e1, e2, hl⟩
        · by_cases hbb : τ / 4 = b
          · by_cases hck : t' / 4 = k
            · rw [hbb, hck] at e1 e2
              exact ⟨⟨e1, e2⟩, by omega⟩
            · exact (hmax (b + 1) q (t' / 4 + 1) (by omega) (by omega) (by omega) (by omega)
                (by omega) (hbb ▸ e2)).elim
          · exact (hmax (τ / 4) q (t' / 4) (by omega) (by omega) (by omega) (by omega)
              (by omega) e1).elim
        · exact (hmax (τ / 4 + 1) q (t' / 4) (by omega) (by omega) (by omega) (by omega)
            (by omega) e2).elim
  · -- on `l^k`: the translate `q − 1` meets `l^k + P_jP_i` above its base (Claim 3.4)
    rw [hsplit, ← add_assoc] at e
    have hR := (h.side_facts hm hst).1 _ (hprev τ (by omega) h2)
    have hray : embPt P τ + shiftPt P i j ((q - 1 : ℕ) : ℤ) = shieldRayPt P i j k r := by
      have e2 : embPt P τ + shiftPt P i j ((q - 1 : ℕ) : ℤ) =
          h.cut.cutPt (h.cut.m + r) - shiftPt P i j 1 := by rw [← e]; simp
      rw [e2, h.cut.cutPt_ray1 (by omega)]
      have hc : h.cut.d1.coefficient = 1 := rfl
      have hend : (h.cut.X1, h.cut.y1) = glueMid P k := by
        rw [← h.cut_end, embPt_bond P hk (by norm_num : (2 : ℕ) ≤ 4)]
        simp only [glueMid, scale4Midpoint]
        rcases segPt_cases (pathPos_adjacent P hk) with ⟨e0, e1, eq⟩ | ⟨e0, e1, eq⟩ |
            ⟨e0, e1, eq⟩ | ⟨e0, e1, eq⟩ <;> rw [eq] <;> refine Prod.ext ?_ ?_ <;> dsimp only <;>
          push_cast <;> omega
      have hX := congrArg Prod.fst hend
      have hY := congrArg Prod.snd hend
      simp only at hX hY
      rw [hc]
      refine Prod.ext ?_ ?_ <;>
        simp only [shieldRayPt, shieldBase, shiftPt, Prod.fst_sub, Prod.snd_sub, Prod.fst_add,
          Prod.snd_add, hX, hY] <;> push_cast <;> ring
    rw [hray] at hR
    exact absurd hR (not_closedRight_of_strictLeft _ ((h.claim34 r).2.2 hr))

end Confine

theorem scale4_of_transEq {law : Model.InteractionLaw (GluePort Label)} (P : TypedPath 2 law)
    (i j b c : ℕ) (q : ℤ) (e : pathPos P b + q • (pathPos P j - pathPos P i) = pathPos P c) :
    scale4Position (pathPos P b) + shiftPt P i j q = scale4Position (pathPos P c) := by
  obtain ⟨e0, e1⟩ := (transEq_iff P i j b c q).mp e
  refine Prod.ext ?_ ?_ <;> simp only [scale4Position, shiftPt, Prod.fst_add, Prod.snd_add] <;>
    linarith

section Confine2

variable {S : System 2 Label} {P : TypedPath 2 S.glue.interactionLaw} {i j k m₀ u m v s : ℕ}
  {a : ℤ} {f : ℤ → Point}

/-- Micro points `t ∈ [4v, 4k + 2]` of `E[P]` are on `h_n`. -/
theorem IsShield.sideCut_onCut_E (h : IsShield S P i j k) (hst : OrdinaryState h m₀ u m v s a f)
    {t : ℕ} (h1 : 4 * v ≤ t) (h2 : t ≤ 4 * k + 2) : (h.sideCut hst).OnCut (embPt P t) := by
  have hum := hst.contact.um
  have hmv := hst.contact.mv
  refine ⟨((((-a).toNat + 4 * (m - u) + (t - 4 * v)) : ℕ) : ℤ), ?_⟩
  rw [h.sideCut_cutPt_core hst (by unfold sideLen; omega), sideFn_R3 hst (by omega)]
  congr 1
  omega

/-- **Row 36f — confinement for all `q ≥ 1`** (I6, mrw. 2114–2225; repaired scope F2 §1.2:
`q = 1` included, exit half-edge case (e) included).  For the extremal contact `(b, t, m')` of
an ordinary state, every translate `E[P_{b..m}] + q·P_iP_j`, `q ≥ 1`, lies in `H_n`. -/
theorem IsShield.confinement (h : IsShield S P i j k) (hm : IsDominant P i j k m₀)
    (hst : OrdinaryState h m₀ u m v s a f) {b t m' : ℕ}
    (hext : ExtremalContact P i j k u m b t m') : ∀ q : ℕ, 1 ≤ q → Confined h hst b q := by
  have hk := h.lt_len
  have hlo := hst.contact.lo
  have hum := hst.contact.um
  have hmv := hst.contact.mv
  have hvk := hst.contact.hi
  have hub := hext.cand.1
  have hbm := hext.cand.2.1
  intro q
  induction q using Nat.strong_induction_on with
  | _ q ih =>
    intro hq τ h1 h2
    rcases eq_or_lt_of_le hq with rfl | hq2
    · -- `q = 1`: the translate is part of `h_n`
      left
      refine ⟨((((-a).toNat + (4 * m - τ)) : ℕ) : ℤ), ?_⟩
      rw [h.sideCut_cutPt_core hst (by unfold sideLen; omega), sideFn_R2 hst (by omega) (by omega)]
      simp only [Nat.cast_one]
      congr 2
      omega
    · have hprev : Confined h hst b (q - 1) := ih (q - 1) (by omega) (by omega)
      by_cases hon : (h.sideCut hst).OnCut (embPt P τ + shiftPt P i j q)
      · exact Or.inl hon
      · -- every later point of the translate is off `h_n`
        have hoff : ∀ τ', τ ≤ τ' → τ' ≤ 4 * m →
            ¬(h.sideCut hst).OnCut (embPt P τ' + shiftPt P i j q) := by
          intro τ' h1' h2' hon'
          rcases eq_or_lt_of_le (show 4 * b ≤ τ' by omega) with heq | hlt
          · exact hon (by rw [show τ = τ' by omega]; exact hon')
          · obtain ⟨⟨eA, eB⟩, hτ'⟩ := hst.contact_step hm hext (by omega) hprev hlt h2' hon'
            apply hon
            obtain ⟨eA0, eA1⟩ := (transEq_iff P i j _ _ _).mp eA
            obtain ⟨eB0, eB1⟩ := (transEq_iff P i j _ _ _).mp eB
            have e : embPt P τ + shiftPt P i j q = embPt P (4 * k + (τ - 4 * b)) := by
              rw [show τ = 4 * b + (τ - 4 * b) by omega, embPt_bond P (by omega) (by omega),
                embPt_bond P hk (by omega), show 4 * b + (τ - 4 * b) - 4 * b = τ - 4 * b by omega]
              refine Prod.ext ?_ ?_ <;> simp only [segPt, shiftPt, Prod.fst_add, Prod.snd_add]
              · rw [← eA0, ← eB0]; ring
              · rw [← eA1, ← eB1]; ring
            rw [e]
            exact h.sideCut_onCut_E hst (by omega) (by omega)
        -- walk from `P_m + q·w = f 0 + q·w` back to `τ`
        have hstep : ∀ r < 4 * m - τ, UnitStep (embPt P (4 * m - r) + shiftPt P i j q)
            (embPt P (4 * m - (r + 1)) + shiftPt P i j q) := by
          intro r hr
          apply unitStep_add
          rw [show 4 * m - r = 4 * m - (r + 1) + 1 by omega]
          exact (embPt_step P (by omega)).symm
        have hpar := (h.sideCut hst).pointParity_walk
          (fun r => embPt P (4 * m - r) + shiftPt P i j q) (4 * m - τ) hstep
          (fun r hr => hoff _ (by omega) (by omega)) (4 * m - τ) le_rfl
        simp only [Nat.sub_zero] at hpar
        rw [show 4 * m - (4 * m - τ) = τ by omega, ← hst.f0] at hpar
        refine Or.inr ⟨hon, ?_⟩
        rw [hpar]
        exact (hst.fq_strictRight (by omega) le_rfl).2

/-- **Row 36g — monotonicity** (I7, mrw. 2222–2225; F2 §1.3).  `P_{m'} = P_b + t·w ∈ H_n`
(row 36f), and `H_n ∩ E[P_{i+1..k}] = E[P_{v..k}]` (row 36d), so `m ≤ v ≤ m'`. -/
theorem IsShield.next_index_monotone (h : IsShield S P i j k) (hm : IsDominant P i j k m₀)
    (hst : OrdinaryState h m₀ u m v s a f) {b t m' : ℕ}
    (hext : ExtremalContact P i j k u m b t m') : m ≤ v ∧ v ≤ m' := by
  have hk := h.lt_len
  obtain ⟨hub, hbm, ht, hm1, hm2, e⟩ := hext.cand
  have hR := h.confinement hm hst hext t ht (4 * b) le_rfl (by omega)
  rw [embPt_tile P (by have := hst.contact.mv; have := hst.contact.hi; omega),
    scale4_of_transEq P i j b m' t e, ← embPt_tile P (by omega)] at hR
  have := ((h.side_facts hm hst).2 (4 * m') (by omega) (by omega)).mp hR
  exact ⟨hst.contact.mv, by omega⟩

end Confine2

end MRW20

end Tile



end

-- source: Tile.MRW20.CaseA
section

namespace Tile

namespace MRW20

open Geometry Geometry.Planar ATAM ATAM.Paths

variable {Label : Type*} [DecidableEq Label]

theorem pumpBlock_pos {law : Model.InteractionLaw (GluePort Label)} (P : TypedPath 2 law)
    {i j : ℕ} (hij : i < j) (hj : j < P.nodes.length) {c : ℕ} {x : Position 2}
    (hx : x ∈ P.pumpBlock i j hij hj c) :
    ∃ ρ < j - i, x = pathPos P (i + 1 + ρ) + (c : ℤ) • (pathPos P j - pathPos P i) := by
  obtain ⟨ρ, hρ, rfl⟩ := hx
  refine ⟨ρ, hρ, ?_⟩
  rw [P.pumpWord_eq i j hij hj c ρ hρ, pathPos_eq_getElem P (n := i + 1 + ρ) (by omega),
    pathPos_eq_getElem P hj, pathPos_eq_getElem P (n := i) (by omega)]
  funext d
  simp only [Node.translate, Position.translate, TypedPath.pumpVector, Pi.add_apply,
    Pi.smul_apply, Pi.sub_apply, nsmul_eq_mul, smul_eq_mul]
  ring

theorem scale4_translate {law : Model.InteractionLaw (GluePort Label)} (P : TypedPath 2 law)
    (i j : ℕ) (p : Position 2) (q : ℤ) :
    scale4Position (p + q • (pathPos P j - pathPos P i)) = scale4Position p + shiftPt P i j q := by
  refine Prod.ext ?_ ?_ <;>
    simp only [scale4Position, shiftPt, Prod.fst_add, Prod.snd_add, Pi.add_apply, Pi.smul_apply,
      Pi.sub_apply, smul_eq_mul] <;> ring

section CaseA

variable {S : System 2 Label} {P : TypedPath 2 S.glue.interactionLaw} {i j k m₀ u m v s : ℕ}
  {a : ℤ} {f : ℤ → Point}

/-- **Row 36h — Case A** (I8, mrw. 2229–2245; X5: no Lemma B.1).  If the extremal contact
reaches `m' = m`, then `P` pumps between `u` and `v`, with pumping vector
`P_uP_v = P_iP_j`. -/
theorem IsShield.caseA_pumps (htemperature : S.TemperatureOne) {parent : Node 2 (GluePort Label)}
    (hP : SeedAnchored S parent P) (h : IsShield S P i j k) (hm : IsDominant P i j k m₀)
    (hst : OrdinaryState h m₀ u m v s a f) {b t m' : ℕ}
    (hext : ExtremalContact P i j k u m b t m') (hA : m' = m) : PumpsWithVector S P i j := by
  have hk := h.lt_len
  have hlo := hst.contact.lo
  have hum := hst.contact.um
  have hmv := hst.contact.mv
  have hvk := hst.contact.hi
  have hw := h.vector_east
  have hshift := hst.contact.shift
  have hsh0 := congrFun hshift 0
  simp only [Pi.sub_apply] at hsh0
  obtain ⟨hub, hbm, ht, -, -, he⟩ := hext.cand
  subst hA
  have hvm := (h.next_index_monotone hm hst hext).2
  have hmv' : m' = v := le_antisymm hmv hvm
  subst hmv'
  have huv : u < m' := by
    rcases eq_or_lt_of_le hum with rfl | hlt
    · omega
    · exact hlt
  have hside := h.side_facts hm hst
  have hconf := h.confinement hm hst hext
  -- `t = 1` and `b = u`
  have hbu : b = u := by
    obtain ⟨e0, e1⟩ := (transEq_iff P i j _ _ _).mp he
    rcases eq_or_lt_of_le ht with rfl | ht2
    · have e1 : pathPos P u + (pathPos P j - pathPos P i) = pathPos P m' := by
        rw [← hshift, add_sub_cancel]
      have he' := he
      simp only [Nat.cast_one, one_smul] at he'
      exact pathPos_inj P (by omega) (by omega) (add_right_cancel (he'.trans e1.symm))
    · exfalso
      have hsh1 := congrFun hshift 1
      simp only [Pi.sub_apply] at hsh1
      have e' : pathPos P b + ((t - 1 : ℕ) : ℤ) • (pathPos P j - pathPos P i) = pathPos P u := by
        rw [transEq_iff]
        push_cast [Nat.cast_sub (by omega : 1 ≤ t)]
        constructor <;> nlinarith
      have hR := hconf (t - 1) (by omega) (4 * b) le_rfl (by omega)
      rw [embPt_tile P (by omega), scale4_of_transEq P i j _ _ _ e', ← embPt_tile P (by omega)] at hR
      have := (hside.2 (4 * u) (by omega) (by omega)).mp hR
      omega
  subst hbu
  have hmaxc : ∀ b' q' c : ℕ, b < b' → b' ≤ m' → 1 ≤ q' → i + 1 ≤ c → c ≤ k →
      pathPos P b' + (q' : ℤ) • (pathPos P j - pathPos P i) = pathPos P c → False := by
    intro b' q' c hb' hb'm hq' hc1 hc2 e
    rcases hext.max b' q' c ⟨by omega, hb'm, hq', hc1, hc2, e⟩ with h | ⟨h, -⟩ <;> omega
  -- block points are translates `P_{b'} + c·w`, `b' ∈ [u+1, v]`, inside `H_n` for `c ≥ 1`
  have hvec : pathPos P m' - pathPos P b = pathPos P j - pathPos P i := hshift
  have hblock : ∀ c x, x ∈ P.pumpBlock b m' huv (by omega) c →
      ∃ b', b < b' ∧ b' ≤ m' ∧ x = pathPos P b' + (c : ℤ) • (pathPos P j - pathPos P i) := by
    intro c x hx
    obtain ⟨ρ, hρ, rfl⟩ := pumpBlock_pos P huv (by omega) hx
    exact ⟨b + 1 + ρ, by omega, by omega, by rw [hvec]⟩
  have hinH : ∀ c b' : ℕ, 1 ≤ c → b ≤ b' → b' ≤ m' →
      (h.sideCut hst).ClosedRight
        (scale4Position (pathPos P b' + (c : ℤ) • (pathPos P j - pathPos P i))) := by
    intro c b' hc hb1 hb2
    have := hconf c hc (4 * b') (by omega) (by omega)
    rwa [embPt_tile P (by omega), ← scale4_translate] at this
  have hei' : Adjacent (pathPos P (b + 1)) (pathPos P b) := (pathPos_adjacent P (by omega)).symm
  obtain ⟨e, he, -⟩ := Adjacent.existsUnique_direction hei'
  have hei : Position.translate e.step (P.nodes[b + 1]'(by omega)).1 =
      (P.nodes[b]'(by omega)).1 := by
    rw [← pathPos_eq_getElem P (n := b + 1) (by omega), ← pathPos_eq_getElem P (n := b) (by omega)]
    exact he.symm
  have hlab : (P.nodes[m']'(by omega)).2 e.opposite = (P.nodes[b]'(by omega)).2 e.opposite := by
    have ty := hst.contact.typed
    rw [pathNode_eq_getElem P (n := b) (by omega), pathNode_eq_getElem P (n := m') (by omega)] at ty
    rw [ty]
  have hprod : ProduciblePath S P := ⟨parent, hP⟩
  have h33 := h.claim33 hprod
  obtain ⟨R, hR, hanch, -⟩ := P.pumpCertificate_ray S htemperature hP b m' huv (by omega) e hei hlab
    (fun c c' hcc => by
      rw [Set.disjoint_left]
      intro x hx hx'
      obtain ⟨b1, hb1, hb1', rfl⟩ := hblock c x hx
      obtain ⟨b2, hb2, hb2', e2⟩ := hblock c' _ hx'
      -- `P_{b1} = P_{b2} + (c' − c)·w`
      have e3 : pathPos P b2 + ((c' - c : ℕ) : ℤ) • (pathPos P j - pathPos P i) = pathPos P b1 := by
        have := congrArg (fun y => y - (c : ℤ) • (pathPos P j - pathPos P i)) e2
        simp only [add_sub_cancel_right] at this
        rw [this]
        funext d
        simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
        push_cast [Nat.cast_sub hcc.le]
        ring
      have hR := hinH (c' - c) b2 (by omega) (by omega) hb2'
      rw [e3, ← embPt_tile P (by omega)] at hR
      have := (hside.2 (4 * b1) (by omega) (by omega)).mp hR
      have hb1v : b1 = m' := by omega
      subst hb1v
      exact hmaxc b2 (c' - c) b1 hb2 hb2' (by omega) (by omega) (by omega) e3)
    (fun c hc => by
      rw [Set.disjoint_left]
      intro x hx hxs
      obtain ⟨b1, hb1, hb1', rfl⟩ := hblock c x hx
      have hR := hside.1 _ (hinH c b1 hc (by omega) hb1')
      exact not_closedRight_of_strictLeft _ (h33.1 _ hxs) hR)
    (fun c hc => by
      rw [Set.disjoint_left]
      intro x hx ⟨n, hn, hnx⟩
      obtain ⟨b1, hb1, hb1', rfl⟩ := hblock c x hx
      rw [P.pumpWord_of_le b m' huv (by omega) hn, ← pathPos_eq_getElem P (by omega)] at hnx
      have hR := hinH c b1 hc (by omega) hb1'
      rw [← hnx] at hR
      by_cases hni : n ≤ i
      · exact not_closedRight_of_strictLeft _ (h33.2 n hni) (hside.1 _ hR)
      · rw [← embPt_tile P (by omega)] at hR
        have := (hside.2 (4 * n) (by omega) (by omega)).mp hR
        omega)
  exact ⟨b, m', huv, by omega, ⟨parent, R, hR, hanch⟩, hshift⟩

end CaseA

end MRW20

end Tile



end

-- source: Tile.MRW20.CaseB
section

namespace Tile

namespace MRW20

open Geometry Geometry.Planar ATAM ATAM.Paths

variable {Label : Type*} [DecidableEq Label]

section Curve

variable {law : Model.InteractionLaw (GluePort Label)} (P : TypedPath 2 law) (i j b m t : ℕ)
  (f : ℤ → Point)

end Curve

section Extremal

variable {law : Model.InteractionLaw (GluePort Label)} {P : TypedPath 2 law} {i j k u m b t m' : ℕ}

/-- E1: no contact with a first index beyond `b`. -/
theorem ExtremalContact.no_later (hext : ExtremalContact P i j k u m b t m') {b' q c : ℕ}
    (hb : b < b') (hb' : b' ≤ m) (hq : 1 ≤ q) (hc1 : i + 1 ≤ c) (hc2 : c ≤ k)
    (e : pathPos P b' + (q : ℤ) • (pathPos P j - pathPos P i) = pathPos P c) : False := by
  have := hext.cand.1
  rcases hext.max b' q c ⟨by omega, hb', hq, hc1, hc2, e⟩ with h | ⟨h, -⟩ <;> omega

/-- E2: no contact from `b` with an exponent beyond `t`. -/
theorem ExtremalContact.no_higher (hext : ExtremalContact P i j k u m b t m') {q c : ℕ}
    (hq : t < q) (hc1 : i + 1 ≤ c) (hc2 : c ≤ k)
    (e : pathPos P b + (q : ℤ) • (pathPos P j - pathPos P i) = pathPos P c) : False := by
  have := hext.cand.2.2.1
  rcases hext.max b q c ⟨hext.cand.1, hext.cand.2.1, by omega, hc1, hc2, e⟩ with h | ⟨-, h⟩ <;>
    omega

end Extremal

section Side

variable {S : System 2 Label} {P : TypedPath 2 S.glue.interactionLaw} {i j k m₀ u m v s : ℕ}
  {a : ℤ} {f : ℤ → Point}

theorem IsShield.cut_X1 (h : IsShield S P i j k) : h.cut.X1 = (glueMid P k).1 := by
  rw [← embPt_glueMid P h.lt_len, h.cut_end]

end Side

section NoExit

variable {S : System 2 Label} {P : TypedPath 2 S.glue.interactionLaw} {i j k m₀ u m v s : ℕ}
  {a : ℤ} {f : ℤ → Point}

end NoExit

section CaseB

variable {S : System 2 Label} {P : TypedPath 2 S.glue.interactionLaw} {i j k m₀ u m v s : ℕ}
  {a : ℤ} {f : ℤ → Point}

end CaseB

end MRW20

end Tile



end

-- source: Tile.MRW20.ClaimR
section

namespace Tile

namespace MRW20

open Geometry Geometry.Planar ATAM ATAM.Paths

variable {Label : Type*} [DecidableEq Label]

section Defs

variable {law : Model.InteractionLaw (GluePort Label)}

end Defs

section R3

variable {S : System 2 Label} {P : TypedPath 2 S.glue.interactionLaw} {i j k m₀ u m v s : ℕ}
  {a : ℤ} {f : ℤ → Point}

theorem shiftPt_natZero (P : TypedPath 2 S.glue.interactionLaw) (i j : ℕ) :
    shiftPt P i j ((0 : ℕ) : ℤ) = 0 :=
  Prod.ext (by simp [shiftPt]) (by simp [shiftPt])

/-- Q22 (F2 §3): in an ordinary state `u < m` (`u = m` puts `P_m + w = P_v` on `c`, against H3). -/
theorem OrdinaryState.u_lt_m {h : IsShield S P i j k} (hst : OrdinaryState h m₀ u m v s a f) :
    u < m := by
  rcases eq_or_lt_of_le hst.contact.um with heq | hlt
  · exfalso
    have hk := h.lt_len
    have hlo := hst.contact.lo
    have hmv := hst.contact.mv
    have hvk := hst.contact.hi
    have hon : h.cut.OnCut (f 0 + shiftPt P i j 1) := by
      rw [hst.shape.endpoint, ← heq, hst.uv, ← embPt_tile P (by omega)]
      exact h.onCut_embPt (by omega) (by omega)
    exact hst.sep1 le_rfl hon
  · exact hlt

/-- **Claim R, the block exclusion** (P4-2 §1 item 5, §2.3).  With E1, E2 for the extremal
contact `(u, 1, v)`, L and Ẽ1: no `P_b + q·w` (`u < b ≤ v`, `q ≥ 1`) is in `M`. -/
theorem OrdinaryState.claimR_noJ {h : IsShield S P i j k} (hst : OrdinaryState h m₀ u m v s a f)
    (hext : ExtremalContact P i j k u m u 1 v) (hL : NoIntermediateContact P i j k m v)
    (hE : NoHigherContact P i j k m v) {b q d : ℕ} (hb1 : u < b) (hb2 : b ≤ v) (hq : 1 ≤ q)
    (hd1 : i + 1 ≤ d) (hd2 : d ≤ k)
    (e : pathPos P b + (q : ℤ) • (pathPos P j - pathPos P i) = pathPos P d) : False := by
  rcases le_or_gt b m with hbm | hbm
  · exact hext.no_later hb1 hbm hq hd1 hd2 e
  rcases eq_or_lt_of_le hq with rfl | hq2
  · rcases lt_or_eq_of_le hb2 with hbv | rfl
    · exact hL b hbm hbv d hd1 hd2 e
    · -- `P_v + w = P_u + 2·w`, against E2
      refine hext.no_higher (q := 2) (c := d) (by norm_num) hd1 hd2 ?_
      have hs := hst.contact.shift
      have h0 := congrFun hs 0
      have h1 := congrFun hs 1
      simp only [Pi.sub_apply] at h0 h1
      rw [transEq_iff] at e ⊢
      push_cast at e ⊢
      constructor <;> linarith [e.1, e.2]
  · exact hE b hbm hb2 q hq2 d hd1 hd2 e

/-- A point of `E[P_{m..v}] + q·w` after its start is not a point of `E[P_{v..k}]` or of the
exit half-edge. -/
theorem OrdinaryState.claimR_noE {h : IsShield S P i j k} (hst : OrdinaryState h m₀ u m v s a f)
    (hext : ExtremalContact P i j k u m u 1 v) (hL : NoIntermediateContact P i j k m v)
    (hE : NoHigherContact P i j k m v) {q τ t' : ℕ} (hq : 1 ≤ q) (h1 : 4 * m < τ)
    (h2 : τ ≤ 4 * v) (h1' : 4 * v ≤ t') (h2' : t' ≤ 4 * k + 2)
    (e : embPt P τ + shiftPt P i j q = embPt P t') : False := by
  have hk := h.lt_len
  have hlo := hst.contact.lo
  have hum := hst.u_lt_m
  have hvk := hst.contact.hi
  by_cases hτ : τ % 4 = 0
  · have eb : embPt P τ = scale4Position (pathPos P (τ / 4)) := by
      rw [← embPt_tile P (by omega)]; congr 1; omega
    rw [eb] at e
    have ht' : t' % 4 = 0 := by
      refine embPt_tile_index P (by omega) ?_ e.symm
      simp only [scale4Position, shiftPt, Prod.fst_add, Prod.snd_add]
      exact ⟨by rw [← mul_add]; exact dvd_mul_right _ _,
        by rw [← mul_add]; exact dvd_mul_right _ _⟩
    have ec : embPt P t' = scale4Position (pathPos P (t' / 4)) := by
      rw [← embPt_tile P (by omega)]; congr 1; omega
    rw [ec] at e
    exact hst.claimR_noJ hext hL hE (b := τ / 4) (d := t' / 4) (by omega) (by omega) hq
      (by omega) (by omega) (transEq_of_scale4 P i j _ _ _ e)
  · by_cases ht' : t' % 4 = 0
    · exfalso
      have ec : embPt P t' = scale4Position (pathPos P (t' / 4)) := by
        rw [← embPt_tile P (by omega)]; congr 1; omega
      rw [ec] at e
      have e' : embPt P τ = scale4Position (pathPos P (t' / 4)) - shiftPt P i j q := by
        rw [← e]; simp
      refine hτ (embPt_tile_index P (by omega) ?_ e')
      simp only [scale4Position, shiftPt, Prod.fst_sub, Prod.snd_sub]
      exact ⟨by rw [← mul_sub]; exact dvd_mul_right _ _, by rw [← mul_sub]; exact dvd_mul_right _ _⟩
    · have eτ : τ = 4 * (τ / 4) + τ % 4 := (Nat.div_add_mod τ 4).symm
      have et : t' = 4 * (t' / 4) + t' % 4 := (Nat.div_add_mod t' 4).symm
      rw [eτ, et] at e
      rcases embPt_overlap P i j q (b := τ / 4) (c := t' / 4) (by omega) (by omega)
          ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ e with ⟨e1, e2, hl⟩ | ⟨e1, e2, hl⟩
      · by_cases hd : t' / 4 = k
        · rw [hd] at e1
          exact hst.claimR_noJ hext hL hE (b := τ / 4) (d := k) (by omega) (by omega) hq
            (by omega) le_rfl e1
        · exact hst.claimR_noJ hext hL hE (b := τ / 4 + 1) (d := t' / 4 + 1) (by omega)
            (by omega) hq (by omega) (by omega) e2
      · exact hst.claimR_noJ hext hL hE (b := τ / 4 + 1) (d := t' / 4) (by omega) (by omega) hq
          (by omega) (by omega) e2

/-- **Claim R, R3: points of `E[P_{m..v}] + q·w` after its start are off `h_n`**
(P4-2 §2.2 for `q = 1`, §2.3 for `q ≥ 2` under confinement of the translate `q − 1`). -/
theorem OrdinaryState.claimR_off {h : IsShield S P i j k} (hm : IsDominant P i j k m₀)
    (hst : OrdinaryState h m₀ u m v s a f) (hext : ExtremalContact P i j k u m u 1 v)
    (hL : NoIntermediateContact P i j k m v) (hE : NoHigherContact P i j k m v) {q : ℕ}
    (hq : 1 ≤ q) (hprev : 2 ≤ q → ConfinedA h hst (q - 1)) {τ : ℕ} (h1 : 4 * m < τ)
    (h2 : τ ≤ 4 * v) : ¬(h.sideCut hst).OnCut (embPt P τ + shiftPt P i j q) := by
  intro hon
  have hk := h.lt_len
  have hlo := hst.contact.lo
  have hum := hst.u_lt_m
  have hvk := hst.contact.hi
  have hside := h.side_facts hm hst
  have hsplit : shiftPt P i j q = shiftPt P i j ((q - 1 : ℕ) : ℤ) + shiftPt P i j 1 := by
    rw [← shiftPt_add]; congr 1; push_cast [Nat.cast_sub hq]; ring
  -- the translate `q − 1` of the point, in `H_n` when `q ≥ 2`, on `c` when `q = 1`
  have hprevpt : (2 ≤ q → (h.sideCut hst).ClosedRight
      (embPt P τ + shiftPt P i j ((q - 1 : ℕ) : ℤ))) ∧
      (q = 1 → embPt P τ + shiftPt P i j ((q - 1 : ℕ) : ℤ) = embPt P τ) := by
    refine ⟨fun hq2 => hprev hq2 τ (by omega) h2, fun hq1 => ?_⟩
    rw [hq1, show 1 - 1 = 0 from rfl, shiftPt_natZero, add_zero]
  have hEc : h.cut.OnCut (embPt P τ) := h.onCut_embPt (by omega) (by omega)
  rcases h.sideCut_onCut hst hon with ⟨z, hz, e⟩ | ⟨t', h1', h2', e⟩ | ⟨t', h1', h2', e⟩ |
      ⟨r, hr, e⟩
  · -- on `f + w`
    rw [hsplit, ← add_assoc] at e
    have e' := add_right_cancel e
    rcases eq_or_lt_of_le hq with hq1 | hq2
    · rw [hprevpt.2 hq1.symm] at e'
      have hz0 := (hst.inC z hz).2.mp (by rw [← e']; exact hEc)
      rw [hz0, hst.f0] at e'
      have := embPt_inj P (by omega) (by omega) e'
      omega
    · have hR := hprevpt.1 hq2
      rw [e'] at hR
      obtain ⟨hz0, -⟩ := hst.f_closedRight hm hz hR
      rw [hz0, hst.shape.endpoint] at e'
      have hτ : τ % 4 = 0 := by
        have e'' : embPt P τ = scale4Position (pathPos P m) -
            shiftPt P i j ((q - 1 : ℕ) : ℤ) := by rw [← e']; simp
        refine embPt_tile_index P (by omega) ?_ e''
        simp only [scale4Position, shiftPt, Prod.fst_sub, Prod.snd_sub]
        exact ⟨by rw [← mul_sub]; exact dvd_mul_right _ _,
          by rw [← mul_sub]; exact dvd_mul_right _ _⟩
      have eb : embPt P τ = scale4Position (pathPos P (τ / 4)) := by
        rw [← embPt_tile P (by omega)]; congr 1; omega
      rw [eb] at e'
      exact hst.claimR_noJ hext hL hE (b := τ / 4) (q := q - 1) (d := m) (by omega) (by omega)
        (by omega) (by omega) (by omega) (transEq_of_scale4 P i j _ _ _ e')
  · -- on `E[P_{u..m}] + w`
    rw [hsplit, ← add_assoc] at e
    have e' := add_right_cancel e
    rcases eq_or_lt_of_le hq with hq1 | hq2
    · rw [hprevpt.2 hq1.symm] at e'
      have := embPt_inj P (by omega) (by omega) e'
      omega
    · have hR := hprevpt.1 hq2
      rw [e'] at hR
      have := (hside.2 t' (by omega) (by omega)).mp hR
      omega
  · -- on `E[P_{v..k}] ∪ [P_k, l^k(0)]`
    exact hst.claimR_noE hext hL hE hq h1 h2 h1' h2' e
  · -- on `l^k`: the translate `q − 1` meets `l^k + P_jP_i` above its base (Claim 3.4)
    have hray : embPt P τ + shiftPt P i j ((q - 1 : ℕ) : ℤ) = shieldRayPt P i j k r := by
      have e2 : embPt P τ + shiftPt P i j ((q - 1 : ℕ) : ℤ) =
          h.cut.cutPt (h.cut.m + r) - shiftPt P i j 1 := by
        rw [← e, hsplit, ← add_assoc, add_sub_cancel_right]
      rw [e2, h.cut.cutPt_ray1' r]
      have hc : h.cut.d1.coefficient = 1 := rfl
      have hend : (h.cut.X1, h.cut.y1) = glueMid P k := by rw [← h.cut_end, embPt_glueMid P hk]
      have hX := congrArg Prod.fst hend
      have hY := congrArg Prod.snd hend
      simp only at hX hY
      rw [hc]
      refine Prod.ext ?_ ?_ <;>
        simp only [shieldRayPt, shieldBase, shiftPt, Prod.fst_sub, Prod.snd_sub, Prod.fst_add,
          Prod.snd_add, hX, hY] <;> push_cast <;> ring
    have hL34 := (h.claim34 r).2.2 hr
    rw [← hray] at hL34
    rcases eq_or_lt_of_le hq with hq1 | hq2
    · rw [hprevpt.2 hq1.symm] at hL34
      exact hL34.1 hEc
    · exact not_closedRight_of_strictLeft _ hL34 (hside.1 _ (hprevpt.1 hq2))

/-- **Claim R, R3 confinement** (P4-2 §2.2–2.3): `E[P_{u..v}] + q·w ⊆ H_n` for all `q ≥ 1`. -/
theorem IsShield.claimR_confined (h : IsShield S P i j k) (hm : IsDominant P i j k m₀)
    (hst : OrdinaryState h m₀ u m v s a f) (hext : ExtremalContact P i j k u m u 1 v)
    (hL : NoIntermediateContact P i j k m v) (hE : NoHigherContact P i j k m v) :
    ∀ q : ℕ, 1 ≤ q → ConfinedA h hst q := by
  have hk := h.lt_len
  have hlo := hst.contact.lo
  have hum := hst.u_lt_m
  have hmv := hst.contact.mv
  have hvk := hst.contact.hi
  intro q
  induction q using Nat.strong_induction_on with
  | _ q ih =>
    intro hq τ h1 h2
    have hprev : 2 ≤ q → ConfinedA h hst (q - 1) := fun hq2 => ih (q - 1) (by omega) (by omega)
    rcases le_or_gt τ (4 * m) with hτm | hτm
    · exact h.confinement hm hst hext q hq τ h1 hτm
    · have hoff : ∀ τ', 4 * m < τ' → τ' ≤ 4 * v →
          ¬(h.sideCut hst).OnCut (embPt P τ' + shiftPt P i j q) :=
        fun τ' a b => hst.claimR_off hm hext hL hE hq hprev a b
      -- the anchor `P_v + q·w = P_u + (q + 1)·w`
      have hanchor : (h.sideCut hst).StrictRight (embPt P (4 * v) + shiftPt P i j q) := by
        have hCR : (h.sideCut hst).ClosedRight (embPt P (4 * v) + shiftPt P i j q) := by
          have := h.confinement hm hst hext (q + 1) (by omega) (4 * u) le_rfl (by omega)
          rwa [embPt_tile P (by omega), show ((q + 1 : ℕ) : ℤ) = 1 + q by push_cast; ring,
            shiftPt_add, ← add_assoc, hst.uv, ← embPt_tile P (by omega)] at this
        rcases hCR with hon | hR
        · exact absurd hon (hoff (4 * v) (by omega) le_rfl)
        · exact hR
      -- walk from `P_v + q·w` back to the point
      have hstep : ∀ r < 4 * v - τ, UnitStep (embPt P (4 * v - r) + shiftPt P i j q)
          (embPt P (4 * v - (r + 1)) + shiftPt P i j q) := by
        intro r hr
        apply unitStep_add
        rw [show 4 * v - r = 4 * v - (r + 1) + 1 by omega]
        exact (embPt_step P (by omega)).symm
      have hpar := (h.sideCut hst).pointParity_walk
        (fun r => embPt P (4 * v - r) + shiftPt P i j q) (4 * v - τ) hstep
        (fun r hr => hoff _ (by omega) (by omega)) (4 * v - τ) le_rfl
      simp only [Nat.sub_zero] at hpar
      rw [show 4 * v - (4 * v - τ) = τ by omega] at hpar
      exact Or.inr ⟨hoff τ hτm h2, by rw [hpar]; exact hanchor.2⟩

/-- **Row 36j, Claim R, R3** (F4-2 §1.5 R3; P4-2 §2, HOLDS).  At a `t = 1` Case-B step with
extremal contact `(u, 1, v)`, `m < v`, condition L and Ẽ1, `P` pumps between `u` and `v` with
pumping vector `P_uP_v = P_iP_j`. -/
theorem IsShield.claimR_pump (htemperature : S.TemperatureOne) {parent : Node 2 (GluePort Label)}
    (hP : SeedAnchored S parent P) (h : IsShield S P i j k) (hm : IsDominant P i j k m₀)
    (hst : OrdinaryState h m₀ u m v s a f) (hext : ExtremalContact P i j k u m u 1 v)
    (hmv : m < v) (hL : NoIntermediateContact P i j k m v) (hE : NoHigherContact P i j k m v) :
    PumpsWithVector S P i j := by
  have hk := h.lt_len
  have hlo := hst.contact.lo
  have hum := hst.u_lt_m
  have hvk := hst.contact.hi
  have hshift := hst.contact.shift
  have huv : u < v := by omega
  have hside := h.side_facts hm hst
  have hconf := h.claimR_confined hm hst hext hL hE
  have hvec : pathPos P v - pathPos P u = pathPos P j - pathPos P i := hshift
  have hblock : ∀ c x, x ∈ P.pumpBlock u v huv (by omega) c →
      ∃ b', u < b' ∧ b' ≤ v ∧ x = pathPos P b' + (c : ℤ) • (pathPos P j - pathPos P i) := by
    intro c x hx
    obtain ⟨ρ, hρ, rfl⟩ := pumpBlock_pos P huv (by omega) hx
    exact ⟨u + 1 + ρ, by omega, by omega, by rw [hvec]⟩
  have hinH : ∀ c b' : ℕ, 1 ≤ c → u ≤ b' → b' ≤ v →
      (h.sideCut hst).ClosedRight
        (scale4Position (pathPos P b' + (c : ℤ) • (pathPos P j - pathPos P i))) := by
    intro c b' hc hb1 hb2
    have := hconf c hc (4 * b') (by omega) (by omega)
    rwa [embPt_tile P (by omega), ← scale4_translate] at this
  have hei' : Adjacent (pathPos P (u + 1)) (pathPos P u) := (pathPos_adjacent P (by omega)).symm
  obtain ⟨e, he, -⟩ := Adjacent.existsUnique_direction hei'
  have hei : Position.translate e.step (P.nodes[u + 1]'(by omega)).1 =
      (P.nodes[u]'(by omega)).1 := by
    rw [← pathPos_eq_getElem P (n := u + 1) (by omega), ← pathPos_eq_getElem P (n := u) (by omega)]
    exact he.symm
  have hlab : (P.nodes[v]'(by omega)).2 e.opposite = (P.nodes[u]'(by omega)).2 e.opposite := by
    have ty := hst.contact.typed
    rw [pathNode_eq_getElem P (n := u) (by omega), pathNode_eq_getElem P (n := v) (by omega)] at ty
    rw [ty]
  have hprod : ProduciblePath S P := ⟨parent, hP⟩
  have h33 := h.claim33 hprod
  obtain ⟨R, hR, hanch, -⟩ := P.pumpCertificate_ray S htemperature hP u v huv (by omega) e hei hlab
    (fun c c' hcc => by
      rw [Set.disjoint_left]
      intro x hx hx'
      obtain ⟨b1, hb1, hb1', rfl⟩ := hblock c x hx
      obtain ⟨b2, hb2, hb2', e2⟩ := hblock c' _ hx'
      have e3 : pathPos P b2 + ((c' - c : ℕ) : ℤ) • (pathPos P j - pathPos P i) = pathPos P b1 := by
        have := congrArg (fun y => y - (c : ℤ) • (pathPos P j - pathPos P i)) e2
        simp only [add_sub_cancel_right] at this
        rw [this]
        funext d
        simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
        push_cast [Nat.cast_sub hcc.le]
        ring
      have hR := hinH (c' - c) b2 (by omega) (by omega) hb2'
      rw [e3, ← embPt_tile P (by omega)] at hR
      have := (hside.2 (4 * b1) (by omega) (by omega)).mp hR
      exact hst.claimR_noJ hext hL hE hb2 hb2' (by omega) (by omega) (by omega) e3)
    (fun c hc => by
      rw [Set.disjoint_left]
      intro x hx hxs
      obtain ⟨b1, hb1, hb1', rfl⟩ := hblock c x hx
      have hR := hside.1 _ (hinH c b1 hc (by omega) hb1')
      exact not_closedRight_of_strictLeft _ (h33.1 _ hxs) hR)
    (fun c hc => by
      rw [Set.disjoint_left]
      intro x hx ⟨n, hn, hnx⟩
      obtain ⟨b1, hb1, hb1', rfl⟩ := hblock c x hx
      rw [P.pumpWord_of_le u v huv (by omega) hn, ← pathPos_eq_getElem P (by omega)] at hnx
      have hR := hinH c b1 hc (by omega) hb1'
      rw [← hnx] at hR
      by_cases hni : n ≤ i
      · exact not_closedRight_of_strictLeft _ (h33.2 n hni) (hside.1 _ hR)
      · rw [← embPt_tile P (by omega)] at hR
        have := (hside.2 (4 * n) (by omega) (by omega)).mp hR
        omega)
  exact ⟨u, v, huv, by omega, ⟨parent, R, hR, hanch⟩, hshift⟩

end R3

end MRW20

end Tile



end

-- source: Tile.MRW20.Special
section

namespace Tile

namespace MRW20

open Geometry Geometry.Planar ATAM ATAM.Paths

variable {Label : Type*} [DecidableEq Label]

section Basic

variable {S : System 2 Label} {P : TypedPath 2 S.glue.interactionLaw} {i j k m₀ u m s : ℕ}
  {a : ℤ} {f : ℤ → Point}

/-- The translate of a point `shieldRayPt r` of `l^k + P_jP_i` is the point `r` of `l^k`. -/
theorem IsShield.shieldRayPt_add (h : IsShield S P i j k) (r : ℕ) :
    shieldRayPt P i j k r + shiftPt P i j 1 = h.cut.cutPt (h.cut.m + r) := by
  have hk := h.lt_len
  rw [h.cut.cutPt_ray1' r]
  have hc : h.cut.d1.coefficient = 1 := rfl
  have hend : (h.cut.X1, h.cut.y1) = glueMid P k := by rw [← h.cut_end, embPt_glueMid P hk]
  have hX := congrArg Prod.fst hend
  have hY := congrArg Prod.snd hend
  simp only at hX hY
  rw [hc]
  refine Prod.ext ?_ ?_ <;>
    simp only [shieldRayPt, shieldBase, shiftPt, Prod.fst_add, Prod.snd_add, hX, hY] <;>
    push_cast <;> ring

/-- SC-H4′: a point of `E[P_{u..m}] + w` after `l^k(0)` is off `c`. -/
theorem SpecialState.E_off_cut {h : IsShield S P i j k} (hsp : SpecialState h m₀ u m s a f)
    {τ : ℕ} (h1 : 4 * u + 2 < τ) (h2 : τ ≤ 4 * m) :
    ¬h.cut.OnCut (embPt P τ + shiftPt P i j 1) := by
  intro hon
  have hk := h.lt_len
  have hmk := hsp.m_le_k
  obtain ⟨t', ht1, ht2, et⟩ := hsp.cut_half _ ⟨τ, by omega, h2, rfl⟩ hon
  rw [show t' = 4 * k + (t' - 4 * k) by omega, ← hsp.bond (by omega)] at et
  have := embPt_inj P (by omega) (by omega) (add_right_cancel et)
  omega

/-- SC-H4′ for `g`: `f` meets `E[P_{u..m}] + w` nowhere from `l^k(0)` on. -/
theorem SpecialState.f_ne_E {h : IsShield S P i j k} (hsp : SpecialState h m₀ u m s a f) {z : ℤ}
    (hz : z ≤ 0) {τ : ℕ} (h1 : 4 * u + 2 ≤ τ) (h2 : τ ≤ 4 * m)
    (e : f z = embPt P τ + shiftPt P i j 1) : False := by
  have hk := h.lt_len
  have hmk := hsp.m_le_k
  have hlo := hsp.lo
  obtain ⟨t', ht1, ht2, et⟩ := hsp.bdry_half _ ⟨τ, by omega, h2, rfl⟩ (Or.inl ⟨z, hz, e⟩)
  have et' := et
  rw [show t' = 4 * k + (t' - 4 * k) by omega, ← hsp.bond (by omega)] at et'
  have := embPt_inj P (by omega) (by omega) (add_right_cancel et')
  have hon : h.cut.OnCut (f z) := by rw [e, ← et]; exact h.onCut_embPt (by omega) (by omega)
  have hz0 := (hsp.inC z hz).2.mp hon
  rw [hz0, hsp.f0, ← et] at e
  have := embPt_inj P (by omega) (by omega) e
  omega

/-- `f + w` is strictly right of `c` (H2, H3; as `OrdinaryState.fw_strictRight`). -/
theorem SpecialState.fw_strictRight {h : IsShield S P i j k} (hm : IsDominant P i j k m₀)
    (hsp : SpecialState h m₀ u m s a f) {z : ℤ} (hz : z ≤ 0) :
    h.cut.StrictRight (f z + shiftPt P i j 1) := by
  have hv := h.vector_east
  have heast := hm.eligible.east
  have hcut := hsp.shape.cutoff_nonpos
  have htail : ∀ r : ℕ, h.cut.StrictRight (f (a - r) + shiftPt P i j 1) := by
    intro r
    refine south_strictRight h.cut rfl rfl ?_ ?_
    · rw [h.cut_X0, hsp.shape.tail_pt r]
      simp only [Prod.fst_add]
      rw [hsp.shape.fa_fst]
      have : 0 ≤ (s : ℤ) * (pathPos P j 0 - pathPos P i 0) :=
        mul_nonneg (by positivity) (by omega)
      simp only [shiftPt]
      linarith
    · intro r'
      have e : (((f (a - r) + shiftPt P i j 1).1, (f (a - r) + shiftPt P i j 1).2 - r') : Point) =
          f (a - ((r + r' : ℕ) : ℤ)) + shiftPt P i j 1 := by
        rw [hsp.shape.tail_pt r, hsp.shape.tail_pt (r + r')]
        refine Prod.ext ?_ ?_
        · simp
        · simp only [Prod.snd_add]; push_cast; ring
      rw [e]
      exact hsp.sep1 (by omega)
  rcases le_or_gt z a with hza | hza
  · have := htail (a - z).toNat
    rwa [show a - ((a - z).toNat : ℤ) = z by omega] at this
  · set n : ℕ := (z - a).toNat with hn
    have hstep : ∀ r < n, UnitStep (f (a + r) + shiftPt P i j 1)
        (f (a + (r + 1 : ℕ)) + shiftPt P i j 1) := by
      intro r hr
      apply unitStep_add
      have := hsp.shape.step (a + r) (by omega)
      rwa [show a + ((r + 1 : ℕ) : ℤ) = a + r + 1 by push_cast; ring]
    have hpar := h.cut.pointParity_walk (fun r => f (a + r) + shiftPt P i j 1) n hstep
      (fun r hr => hsp.sep1 (by omega)) n le_rfl
    simp only [Nat.cast_zero, add_zero] at hpar
    have h0 := htail 0
    simp only [Nat.cast_zero, sub_zero] at h0
    rw [show a + (n : ℤ) = z by omega] at hpar
    exact ⟨hsp.sep1 hz, by rw [hpar]; exact h0.2⟩

/-- `E[P_{u..m}] + w` after `l^k(0)` is strictly right of `c`. -/
theorem SpecialState.E_strictRight {h : IsShield S P i j k} (hm : IsDominant P i j k m₀)
    (hsp : SpecialState h m₀ u m s a f) {τ : ℕ} (h1 : 4 * u + 2 < τ) (h2 : τ ≤ 4 * m) :
    h.cut.StrictRight (embPt P τ + shiftPt P i j 1) := by
  have hk := h.lt_len
  have hmk := hsp.m_le_k
  have hstep : ∀ r < 4 * m - τ, UnitStep (embPt P (4 * m - r) + shiftPt P i j 1)
      (embPt P (4 * m - (r + 1)) + shiftPt P i j 1) := by
    intro r hr
    apply unitStep_add
    rw [show 4 * m - r = 4 * m - (r + 1) + 1 by omega]
    exact (embPt_step P (by omega)).symm
  have hpar := h.cut.pointParity_walk (fun r => embPt P (4 * m - r) + shiftPt P i j 1)
    (4 * m - τ) hstep (fun r hr => hsp.E_off_cut (by omega) (by omega)) (4 * m - τ) le_rfl
  simp only [Nat.sub_zero] at hpar
  rw [show 4 * m - (4 * m - τ) = τ by omega, ← hsp.f0] at hpar
  exact ⟨hsp.E_off_cut h1 h2, by rw [hpar]; exact (hsp.fw_strictRight hm le_rfl).2⟩

end Basic

section Rho

variable {law : Model.InteractionLaw (GluePort Label)}

end Rho

section RhoState

variable {S : System 2 Label} {P : TypedPath 2 S.glue.interactionLaw} {i j k m₀ u m s : ℕ}
  {a : ℤ} {f : ℤ → Point}

theorem IsShield.rhoCut_m (h : IsShield S P i j k) (hsp : SpecialState h m₀ u m s a f) :
    (h.rhoCut hsp).m = rhoLen u m a :=
  microPathOfFn_len (hstep := hsp.rho_step) (hinj := hsp.rho_inj)

theorem IsShield.rhoCut_pt (h : IsShield S P i j k) (hsp : SpecialState h m₀ u m s a f) {n : ℕ}
    (hn : n ≤ rhoLen u m a) : (h.rhoCut hsp).core.pt n = rhoFn P m a f n :=
  microPathOfFn_pt (hstep := hsp.rho_step) (hinj := hsp.rho_inj) hn

theorem IsShield.rhoCut_cutPt_core (h : IsShield S P i j k) (hsp : SpecialState h m₀ u m s a f)
    {n : ℕ} (hn : n ≤ rhoLen u m a) : (h.rhoCut hsp).cutPt n = rhoFn P m a f n := by
  rw [(h.rhoCut hsp).cutPt_core (by positivity) (by rw [h.rhoCut_m]; exact_mod_cast hn),
    Int.toNat_natCast, h.rhoCut_pt hsp hn]

theorem IsShield.rhoCut_cutPt_neg (h : IsShield S P i j k) (hsp : SpecialState h m₀ u m s a f)
    (r : ℕ) : (h.rhoCut hsp).cutPt (-(r : ℤ)) = f (a - r) := by
  rw [(h.rhoCut hsp).cutPt_ray0 (by omega), hsp.shape.tail_pt r]
  have h0 : (h.rhoCut hsp).core.pt 0 = f a := by
    rw [h.rhoCut_pt hsp (Nat.zero_le _), rhoFn_R1 (Nat.zero_le _)]; simp
  unfold TwoEndedCut.X0 TwoEndedCut.y0
  rw [h0]
  have hc : (h.rhoCut hsp).d0.coefficient = -1 := rfl
  rw [hc]
  refine Prod.ext rfl ?_
  simp only [neg_neg]; ring

theorem IsShield.rhoCut_cutPt_end (h : IsShield S P i j k) (hsp : SpecialState h m₀ u m s a f)
    (r : ℕ) : (h.rhoCut hsp).cutPt ((rhoLen u m a : ℤ) + r) = shieldRayPt P i j k r := by
  rw [← h.rhoCut_m hsp, (h.rhoCut hsp).cutPt_ray1' r]
  have hL : (h.rhoCut hsp).core.pt (h.rhoCut hsp).m = shieldRayPt P i j k 0 := by
    rw [h.rhoCut_m, h.rhoCut_pt hsp le_rfl, hsp.rho_end]
  unfold TwoEndedCut.X1 TwoEndedCut.y1
  rw [hL]
  have hc : (h.rhoCut hsp).d1.coefficient = 1 := rfl
  rw [hc]
  refine Prod.ext rfl ?_
  simp only [shieldRayPt]; push_cast; ring

/-- Points of `ρ`: `f`, `E[P]` on `[4u + 2, 4m]`, or `l^k + P_jP_i` above its base. -/
theorem IsShield.rhoCut_onCut (h : IsShield S P i j k) (hsp : SpecialState h m₀ u m s a f)
    {x : Point} (hx : (h.rhoCut hsp).OnCut x) :
    (∃ z : ℤ, z ≤ 0 ∧ x = f z) ∨ (∃ τ, 4 * u + 2 ≤ τ ∧ τ ≤ 4 * m ∧ x = embPt P τ) ∨
      (∃ r : ℕ, 1 ≤ r ∧ x = shieldRayPt P i j k r) := by
  obtain ⟨t, rfl⟩ := hx
  have hum := hsp.u_lt_m
  have ha := hsp.toNat_cutoff
  rcases le_or_gt t 0 with h0 | h0
  · obtain ⟨r, rfl⟩ : ∃ r : ℕ, t = -(r : ℤ) := ⟨(-t).toNat, by omega⟩
    exact Or.inl ⟨a - r, by have := hsp.shape.cutoff_nonpos; omega, h.rhoCut_cutPt_neg hsp r⟩
  rcases le_or_gt t (rhoLen u m a) with hL | hL
  · obtain ⟨n, rfl⟩ : ∃ n : ℕ, t = n := ⟨t.toNat, by omega⟩
    have hn : n ≤ rhoLen u m a := by exact_mod_cast hL
    rw [h.rhoCut_cutPt_core hsp hn]
    unfold rhoLen at hn
    rcases le_or_gt n (-a).toNat with h1 | h1
    · exact Or.inl ⟨a + n, by omega, rhoFn_R1 h1⟩
    · exact Or.inr (Or.inl ⟨_, by omega, by omega, hsp.rhoFn_R2 h1.le⟩)
  · obtain ⟨r, rfl⟩ : ∃ r : ℕ, t = (rhoLen u m a : ℤ) + r :=
      ⟨(t - rhoLen u m a).toNat, by omega⟩
    exact Or.inr (Or.inr ⟨r, by omega, h.rhoCut_cutPt_end hsp r⟩)

end RhoState

section Regions

variable {S : System 2 Label} {P : TypedPath 2 S.glue.interactionLaw} {i j k m₀ u m s : ℕ}
  {a : ℤ} {f : ℤ → Point}

theorem tau_wPos (P : TypedPath 2 S.glue.interactionLaw) (i j : ℕ) :
    MicroPath.tau (wPos P i j) = shiftPt P i j 1 :=
  Prod.ext (by simp [MicroPath.tau, wPos, shiftPt]) (by simp [MicroPath.tau, wPos, shiftPt])

/-- `ρ ∩ (ρ + w) = ∅`. -/
theorem SpecialState.rho_off_shift {h : IsShield S P i j k} (hm : IsDominant P i j k m₀)
    (hsp : SpecialState h m₀ u m s a f) {y : Point} (hy : (h.rhoCut hsp).OnCut y)
    (hy' : (h.rhoCut hsp).OnCut (y + shiftPt P i j 1)) : False := by
  have hk := h.lt_len
  have hlo := hsp.lo
  have hmk := hsp.m_le_k
  have hum := hsp.u_lt_m
  have hv := h.vector_east
  have hkc := h.mid_k_col
  have hX1 : h.cut.X1 = 2 * (pathPos P k 0 + pathPos P (k + 1) 0) := by
    rw [h.cut_X1]; rfl
  -- the points `shieldRayPt r` (`r ≥ 1`) are strictly left of `c`
  rcases h.rhoCut_onCut hsp hy with ⟨z, hz, rfl⟩ | ⟨τ, h1, h2, rfl⟩ | ⟨r, hr, rfl⟩ <;>
    rcases h.rhoCut_onCut hsp hy' with ⟨z', hz', e⟩ | ⟨τ', h1', h2', e⟩ | ⟨r', hr', e⟩
  · have := (hsp.sep 1 le_rfl).1 z z' hz hz'
    rw [Nat.cast_one] at this
    exact this e
  · exact hsp.sep1 hz (by rw [e]; exact h.onCut_embPt (by omega) (by omega))
  · have hL := (h.claim34 r').2.2 hr'
    rw [← e] at hL
    exact not_closedRight_of_strictLeft _ hL (Or.inr (hsp.fw_strictRight hm hz))
  · exact hsp.f_ne_E hz' h1 h2 e.symm
  · rcases eq_or_lt_of_le h1 with h1 | h1
    · rw [← h1, hsp.bond (by norm_num)] at e
      have := embPt_inj P (by omega) (by omega) e
      omega
    · exact hsp.E_off_cut h1 h2 (by rw [e]; exact h.onCut_embPt (by omega) (by omega))
  · have hL := (h.claim34 r').2.2 hr'
    rw [← e] at hL
    rcases eq_or_lt_of_le h1 with h1 | h1
    · rw [← h1, hsp.bond (by norm_num)] at hL
      exact hL.1 (h.onCut_embPt (by omega) (by omega))
    · exact not_closedRight_of_strictLeft _ hL (Or.inr (hsp.E_strictRight hm h1 h2))
  · rw [h.shieldRayPt_add] at e
    have hon : h.cut.OnCut (f z') := ⟨_, e⟩
    have hz0 := (hsp.inC z' hz').2.mp hon
    rw [hz0, hsp.shape.endpoint] at e
    have hx := congrArg Prod.fst e
    rw [h.cut.cutPt_ray1' r, hX1] at hx
    simp only [scale4Position] at hx
    omega
  · rw [h.shieldRayPt_add, ← h.cutPt_embPt (by omega) (by omega)] at e
    have := h.cut.cutPt_injective e
    rw [h.cut_m] at this
    omega
  · have hx := congrArg Prod.fst e
    simp only [shieldRayPt, shieldBase, shiftPt, Prod.fst_add] at hx
    omega

/-- `ρ + w` is strictly right of `ρ`. -/
theorem SpecialState.shift_strictRight {h : IsShield S P i j k} (hm : IsDominant P i j k m₀)
    (hsp : SpecialState h m₀ u m s a f) (t : ℤ) :
    (h.rhoCut hsp).StrictRight ((h.rhoCut hsp).cutPt t + shiftPt P i j 1) := by
  have hv := h.vector_east
  set ρ := h.rhoCut hsp
  have hoff : ∀ t : ℤ, ¬ρ.OnCut (ρ.cutPt t + shiftPt P i j 1) :=
    fun t hon => hsp.rho_off_shift hm ⟨t, rfl⟩ hon
  have hX0 : ρ.X0 = (f a).1 := by
    unfold TwoEndedCut.X0
    rw [h.rhoCut_pt hsp (Nat.zero_le _), rhoFn_R1 (Nat.zero_le _)]; simp
  have htail : ∀ r : ℕ, ρ.StrictRight (ρ.cutPt (-(r : ℤ)) + shiftPt P i j 1) := by
    intro r
    refine south_strictRight ρ rfl rfl ?_ ?_
    · rw [hX0, h.rhoCut_cutPt_neg hsp, hsp.shape.tail_pt r]
      simp only [Prod.fst_add, shiftPt]
      omega
    · intro r'
      have e : (((ρ.cutPt (-(r : ℤ)) + shiftPt P i j 1).1,
          (ρ.cutPt (-(r : ℤ)) + shiftPt P i j 1).2 - r') : Point) =
          ρ.cutPt (-((r + r' : ℕ) : ℤ)) + shiftPt P i j 1 := by
        rw [h.rhoCut_cutPt_neg hsp, h.rhoCut_cutPt_neg hsp, hsp.shape.tail_pt r,
          hsp.shape.tail_pt (r + r')]
        refine Prod.ext ?_ ?_
        · simp
        · simp only [Prod.snd_add]; push_cast; ring
      rw [e]
      exact hoff _
  rcases le_or_gt t 0 with ht | ht
  · have := htail (-t).toNat
    rwa [show -(((-t).toNat : ℕ) : ℤ) = t by omega] at this
  · set n : ℕ := t.toNat with hn
    have hstep : ∀ r < n, UnitStep (ρ.cutPt (r : ℤ) + shiftPt P i j 1)
        (ρ.cutPt ((r + 1 : ℕ) : ℤ) + shiftPt P i j 1) := by
      intro r hr
      apply unitStep_add
      rw [show ((r + 1 : ℕ) : ℤ) = (r : ℤ) + 1 by push_cast; ring]
      exact ρ.cutPt_unitStep _
    have hpar := ρ.pointParity_walk (fun r => ρ.cutPt (r : ℤ) + shiftPt P i j 1) n hstep
      (fun r hr => hoff _) n le_rfl
    simp only [Nat.cast_zero] at hpar
    have h0 := htail 0
    simp only [Nat.cast_zero, neg_zero] at h0
    rw [show ((n : ℕ) : ℤ) = t by omega] at hpar
    exact ⟨hoff t, by rw [hpar]; exact h0.2⟩

/-- A cell left of two south/north cuts. -/
theorem common_leftCell (κ σ : TwoEndedCut) (h0 : κ.d0 = .negative) (h1 : κ.d1 = .positive)
    (h0' : σ.d0 = .negative) (h1' : σ.d1 = .positive) :
    ∃ z : Cell, κ.LeftCell z ∧ σ.LeftCell z := by
  obtain ⟨B, hB⟩ : ∃ B : ℤ, (∀ t ≤ κ.m, B ≤ (κ.core.pt t).1) ∧
      ∀ t ≤ σ.m, B ≤ (σ.core.pt t).1 := by
    refine ⟨-(∑ t ∈ Finset.range (κ.m + 1), |(κ.core.pt t).1| +
      ∑ t ∈ Finset.range (σ.m + 1), |(σ.core.pt t).1|), fun t ht => ?_, fun t ht => ?_⟩
    · have h1 := Finset.single_le_sum (f := fun t => |(κ.core.pt t).1|)
        (fun _ _ => abs_nonneg _) (Finset.mem_range.mpr (Nat.lt_succ_of_le ht))
      have h2 : 0 ≤ ∑ t ∈ Finset.range (σ.m + 1), |(σ.core.pt t).1| :=
        Finset.sum_nonneg (fun _ _ => abs_nonneg _)
      have h3 := neg_abs_le (κ.core.pt t).1
      linarith
    · have h1 := Finset.single_le_sum (f := fun t => |(σ.core.pt t).1|)
        (fun _ _ => abs_nonneg _) (Finset.mem_range.mpr (Nat.lt_succ_of_le ht))
      have h2 : 0 ≤ ∑ t ∈ Finset.range (κ.m + 1), |(κ.core.pt t).1| :=
        Finset.sum_nonneg (fun _ _ => abs_nonneg _)
      have h3 := neg_abs_le (σ.core.pt t).1
      linarith
  exact ⟨(B - 1, 0),
    (κ.g1_7.2.2.2.2.2.2.2 ⟨h0, h1⟩).1 _ (fun t ht => by have := hB.1 t ht; dsimp only; omega),
    (σ.g1_7.2.2.2.2.2.2.2 ⟨h0', h1'⟩).1 _ (fun t ht => by have := hB.2 t ht; dsimp only; omega)⟩

/-- The right-edge criterion: an edge with an endpoint strictly right of `κ`. -/
theorem rightEdge_of_strictRight (κ : TwoEndedCut) {e : UnitEdge} {p q : Point}
    (hpq : e.Traverses p q) (hq : κ.StrictRight q) : κ.RightEdge e := by
  obtain ⟨f1, f2, -⟩ := κ.flank_parity_of_offcut hpq hq.1
  exact Or.inr ⟨by unfold TwoEndedCut.RightCell; rw [f1]; exact hq.2,
    by unfold TwoEndedCut.RightCell; rw [f2]; exact hq.2⟩

/-- **Row 36c, nesting**: `R_1 ⊆ R_0` — a point whose `−w` translate is right of `ρ` is right
of `ρ`. -/
theorem SpecialState.rho_nest {h : IsShield S P i j k} (hm : IsDominant P i j k m₀)
    (hsp : SpecialState h m₀ u m s a f) {x : Point}
    (hx : (h.rhoCut hsp).ClosedRight (x - shiftPt P i j 1)) : (h.rhoCut hsp).ClosedRight x := by
  set ρ := h.rhoCut hsp
  set ρ₁ := ρ.translate (wPos P i j)
  have htr := ρ.g1_15_translate (wPos P i j)
  rw [tau_wPos] at htr
  have hcut : ∀ t : ℤ, ρ₁.cutPt t = ρ.cutPt t + shiftPt P i j 1 := by
    intro t; rw [ρ.cutPt_translate, tau_wPos]
  have hin : ρ.CurveInClosedRight ρ₁ := by
    rintro e ⟨t, he⟩
    rw [hcut, hcut] at he
    exact rightEdge_of_strictRight ρ he (hsp.shift_strictRight hm (t + 1))
  obtain ⟨z, hz1, hz2⟩ := common_leftCell ρ ρ₁ rfl rfl rfl rfl
  have nest := ρ.g1_11 ρ₁ (by show AxisSign.negative ≠ AxisSign.positive; decide)
    (by show AxisSign.negative ≠ AxisSign.positive; decide) hin z hz1 hz2
  apply nest.2.2.1
  have := (htr.2.2.2.2.2.2.2.2.2 (x - shiftPt P i j 1)).mpr hx
  rwa [sub_add_cancel] at this

/-- `ρ + w` lies in `C`, and its only points on `c` are `l^k` from `l^k(0)` on. -/
theorem SpecialState.shift_in_C {h : IsShield S P i j k} (hm : IsDominant P i j k m₀)
    (hsp : SpecialState h m₀ u m s a f) :
    h.cut.CurveInClosedRight ((h.rhoCut hsp).translate (wPos P i j)) := by
  have hk := h.lt_len
  have hlo := hsp.lo
  have hmk := hsp.m_le_k
  have hum := hsp.u_lt_m
  have ha := hsp.toNat_cutoff
  set ρ := h.rhoCut hsp
  have hcut : ∀ t : ℤ, (ρ.translate (wPos P i j)).cutPt t = ρ.cutPt t + shiftPt P i j 1 := by
    intro t; rw [ρ.cutPt_translate, tau_wPos]
  rintro e ⟨t, he⟩
  rw [hcut, hcut] at he
  have hswap : e.Traverses (ρ.cutPt (t + 1) + shiftPt P i j 1) (ρ.cutPt t + shiftPt P i j 1) := by
    rcases he with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inr ⟨h2, h1⟩
    · exact Or.inl ⟨h2, h1⟩
  -- the strictly-right points: `f + w`, and `E + w` on `(4u + 2, 4m]`
  have hR : ∀ t : ℤ, t < (rhoLen u m a : ℤ) →
      h.cut.StrictRight (ρ.cutPt t + shiftPt P i j 1) := by
    intro t ht
    rcases le_or_gt t 0 with h0 | h0
    · obtain ⟨r, rfl⟩ : ∃ r : ℕ, t = -(r : ℤ) := ⟨(-t).toNat, by omega⟩
      rw [h.rhoCut_cutPt_neg hsp]
      exact hsp.fw_strictRight hm (by have := hsp.shape.cutoff_nonpos; omega)
    · obtain ⟨n, rfl⟩ : ∃ n : ℕ, t = n := ⟨t.toNat, by omega⟩
      have hn : n < rhoLen u m a := by exact_mod_cast ht
      rw [h.rhoCut_cutPt_core hsp hn.le]
      unfold rhoLen at hn
      rcases le_or_gt n (-a).toNat with h1 | h1
      · rw [rhoFn_R1 h1]; exact hsp.fw_strictRight hm (by omega)
      · rw [hsp.rhoFn_R2 h1.le]; exact hsp.E_strictRight hm (by omega) (by omega)
  rcases lt_or_ge t (rhoLen u m a : ℤ) with h1 | h1
  · exact rightEdge_of_strictRight h.cut hswap (hR t h1)
  · -- the north tail of `ρ + w` is the north tail of `c`
    left
    obtain ⟨r, rfl⟩ : ∃ r : ℕ, t = (rhoLen u m a : ℤ) + r := ⟨(t - rhoLen u m a).toNat, by omega⟩
    refine ⟨h.cut.m + r, ?_⟩
    rw [h.rhoCut_cutPt_end hsp, h.shieldRayPt_add,
      show (rhoLen u m a : ℤ) + r + 1 = (rhoLen u m a : ℤ) + ((r + 1 : ℕ) : ℤ) by push_cast; ring,
      h.rhoCut_cutPt_end hsp, h.shieldRayPt_add] at he
    rw [show ((h.cut.m : ℤ) + r + 1) = (h.cut.m : ℤ) + ((r + 1 : ℕ) : ℤ) by push_cast; ring]
    exact he

/-- **Row 36c**: `R_1 ⊆ C`, and points of `c` off `ρ + w` (in particular every tile of
`P_{i+1..k}`) and points strictly left of `c` are outside `R_1`. -/
theorem SpecialState.R1_facts {h : IsShield S P i j k} (hm : IsDominant P i j k m₀)
    (hsp : SpecialState h m₀ u m s a f) :
    (∀ x, (h.rhoCut hsp).ClosedRight (x - shiftPt P i j 1) → h.cut.ClosedRight x) ∧
      (∀ b, i + 1 ≤ b → b ≤ k →
        ¬(h.rhoCut hsp).ClosedRight (scale4Position (pathPos P b) - shiftPt P i j 1)) := by
  have hk := h.lt_len
  have hlo := hsp.lo
  have hmk := hsp.m_le_k
  have hum := hsp.u_lt_m
  set ρ := h.rhoCut hsp
  set ρ₁ := ρ.translate (wPos P i j)
  have htr := ρ.g1_15_translate (wPos P i j)
  rw [tau_wPos] at htr
  have hR1 : ∀ x, ρ₁.ClosedRight x ↔ ρ.ClosedRight (x - shiftPt P i j 1) := by
    intro x
    have := htr.2.2.2.2.2.2.2.2.2 (x - shiftPt P i j 1)
    rwa [sub_add_cancel] at this
  have hon1 : ∀ x, ρ₁.OnCut x ↔ ρ.OnCut (x - shiftPt P i j 1) := by
    intro x
    have := htr.1 (x - shiftPt P i j 1)
    rwa [sub_add_cancel] at this
  obtain ⟨z, hz1, hz2⟩ := common_leftCell h.cut ρ₁ rfl rfl rfl rfl
  have nest := h.cut.g1_11 ρ₁ (by show AxisSign.negative ≠ AxisSign.positive; decide)
    (by show AxisSign.negative ≠ AxisSign.positive; decide) (hsp.shift_in_C hm) z hz1 hz2
  refine ⟨fun x hx => nest.2.2.1 x ((hR1 x).mpr hx), fun b hb1 hb2 hx => ?_⟩
  have hon : h.cut.OnCut (scale4Position (pathPos P b)) := by
    rw [← embPt_tile P (by omega)]; exact h.onCut_embPt (by omega) (by omega)
  have hnot : ¬ρ₁.OnCut (scale4Position (pathPos P b)) := by
    rw [hon1]
    intro hy
    rcases h.rhoCut_onCut hsp hy with ⟨z, hz, e⟩ | ⟨τ, h1, h2, e⟩ | ⟨r, hr, e⟩
    · rw [sub_eq_iff_eq_add] at e
      exact hsp.sep1 hz (by rw [← e]; exact hon)
    · rw [sub_eq_iff_eq_add] at e
      rcases eq_or_lt_of_le h1 with h1 | h1
      · rw [← h1, hsp.bond (by norm_num), ← embPt_tile P (by omega)] at e
        have := embPt_inj P (by omega) (by omega) e
        omega
      · exact hsp.E_off_cut h1 h2 (by rw [← e]; exact hon)
    · rw [sub_eq_iff_eq_add, h.shieldRayPt_add, ← embPt_tile P (by omega),
        ← h.cutPt_embPt (by omega) (by omega)] at e
      have := h.cut.cutPt_injective e
      rw [h.cut_m] at this
      omega
  exact not_closedRight_of_strictLeft _ (nest.2.2.2.2 _ hon hnot) ((hR1 _).mpr hx)

/-- **Row 36c**: the tiles `P_{u+1..k}` are in the closed right side of `ρ`. -/
theorem SpecialState.tiles_right {h : IsShield S P i j k} (hsp : SpecialState h m₀ u m s a f)
    {b : ℕ} (hb1 : u + 1 ≤ b) (hb2 : b ≤ k) :
    (h.rhoCut hsp).ClosedRight (scale4Position (pathPos P b)) := by
  have hk := h.lt_len
  have hlo := hsp.lo
  have hmk := hsp.m_le_k
  have hum := hsp.u_lt_m
  have ha := hsp.toNat_cutoff
  have hik := h.lt_ik
  set ρ := h.rhoCut hsp
  rw [← embPt_tile P (by omega)]
  rcases le_or_gt b m with hbm | hbm
  · left
    refine ⟨(((-a).toNat + (4 * m - 4 * b) : ℕ) : ℤ), ?_⟩
    rw [h.rhoCut_cutPt_core hsp (by unfold rhoLen; omega), hsp.rhoFn_R2 (by omega)]
    congr 1
    omega
  -- points of `c` after `P_m` are off `ρ`
  have hoff : ∀ p : ℤ, ((4 * m - (4 * i + 2) : ℕ) : ℤ) < p → ¬ρ.OnCut (h.cut.cutPt p) := by
    intro p hp hon
    rcases h.rhoCut_onCut hsp hon with ⟨z, hz, e⟩ | ⟨τ, h1, h2, e⟩ | ⟨r, hr, e⟩
    · have hz0 := (hsp.inC z hz).2.mp ⟨p, e⟩
      rw [hz0, hsp.f0, ← h.cutPt_embPt (by omega) (by omega)] at e
      have := h.cut.cutPt_injective e
      omega
    · rw [← h.cutPt_embPt (by omega) (by omega)] at e
      have := h.cut.cutPt_injective e
      omega
    · exact ((h.claim34 r).2.2 hr).1 ⟨p, e⟩
  -- the anchor `l^k(0)`, strictly right of `ρ` (north ray east of `ρ`'s north tail)
  have hv := h.vector_east
  have hX1 : ρ.X1 = (shieldRayPt P i j k 0).1 := by
    unfold TwoEndedCut.X1
    rw [h.rhoCut_m, h.rhoCut_pt hsp le_rfl, hsp.rho_end]
  have hanchor : ρ.StrictRight (h.cut.cutPt h.cut.m) := by
    have hcal := ρ.g1_18_cal (h.cut.X1, h.cut.y1) .positive (Or.inr rfl) 0 (Or.inl rfl)
      (fun n => h.cut.cutPt (h.cut.m + n)) (fun n => h.cut.cutPt_ray1' n)
      (fun n _ => hoff _ (by rw [h.cut_m]; omega)) 0 le_rfl
    simp only [Nat.cast_zero, add_zero] at hcal
    refine hcal.2.2.mpr ?_
    have hXle : ρ.X1 ≤ h.cut.X1 := by
      rw [hX1, h.cut_X1]
      simp only [shieldRayPt, shieldBase, Prod.fst_add]
      omega
    have e1 := TwoEndedCut.ind_false (ρ.d0 = .positive ∧ ρ.X0 ≤ h.cut.X1)
      (fun h => by have := h.1; cases this)
    have e2 := (TwoEndedCut.ind_eq_one_iff (ρ.d1 = .positive ∧ ρ.X1 ≤ h.cut.X1)).mpr ⟨rfl, hXle⟩
    unfold TwoEndedCut.farCount
    rw [e1, e2, (ρ.g1_7.2.2.2.1) ⟨rfl, rfl⟩]
  -- walk along `c` from `l^k(0)` back to `P_b`
  have hstep : ∀ r < h.cut.m - (4 * b - (4 * i + 2)),
      UnitStep (h.cut.cutPt ((h.cut.m - r : ℕ) : ℤ)) (h.cut.cutPt ((h.cut.m - (r + 1) : ℕ) : ℤ)) := by
    intro r hr
    rw [show ((h.cut.m - r : ℕ) : ℤ) = ((h.cut.m - (r + 1) : ℕ) : ℤ) + 1 by omega]
    exact (h.cut.cutPt_unitStep _).symm
  have hpar := ρ.pointParity_walk (fun r => h.cut.cutPt ((h.cut.m - r : ℕ) : ℤ))
    (h.cut.m - (4 * b - (4 * i + 2))) hstep
    (fun r hr => hoff _ (by have := h.cut_m; omega)) _ le_rfl
  simp only [Nat.sub_zero] at hpar
  rw [show h.cut.m - (h.cut.m - (4 * b - (4 * i + 2))) = 4 * b - (4 * i + 2) by
    rw [h.cut_m]; omega, h.cutPt_embPt (by omega) (by omega)] at hpar
  refine Or.inr ⟨fun hon => hoff ((4 * b - (4 * i + 2) : ℕ) : ℤ) (by omega)
    (by rw [h.cutPt_embPt (by omega) (by omega)]; exact hon),
    by rw [hpar]; exact hanchor.2⟩

end Regions

section Pump

variable {S : System 2 Label} {P : TypedPath 2 S.glue.interactionLaw} {i j k m₀ u m s : ℕ}
  {a : ℤ} {f : ℤ → Point}

/-- **Row 36c — the special case pumps** (I3, mrw. 1942–1974; S24, SC-H4′, typed seam B7).
A special state gives a pump between `u` and `k` with pumping vector `P_uP_k = P_iP_j`. -/
theorem IsShield.special_pumps (htemperature : S.TemperatureOne) {parent : Node 2 (GluePort Label)}
    (hP : SeedAnchored S parent P) (h : IsShield S P i j k) (hm : IsDominant P i j k m₀)
    (hsp : SpecialState h m₀ u m s a f) : PumpsWithVector S P i j := by
  have hk := h.lt_len
  have hlo := hsp.lo
  have hmk := hsp.m_le_k
  have hum := hsp.u_lt_m
  have huk : u < k := by omega
  have hshift := hsp.shift_k
  set ρ := h.rhoCut hsp
  obtain ⟨hC, hP1⟩ := hsp.R1_facts hm
  -- `R_t ⊆ R_1` for `t ≥ 1`
  have hRt : ∀ t : ℕ, 1 ≤ t → ∀ y, ρ.ClosedRight (y - shiftPt P i j t) →
      ρ.ClosedRight (y - shiftPt P i j 1) := by
    intro t ht
    induction t with
    | zero => omega
    | succ t ih =>
      intro y hy
      rcases Nat.eq_zero_or_pos t with rfl | ht'
      · simpa using hy
      · apply ih ht'
        apply hsp.rho_nest hm
        rwa [sub_sub, ← shiftPt_add, show ((t : ℕ) : ℤ) + 1 = ((t + 1 : ℕ) : ℤ) by push_cast; ring]
  -- block points lie in `R_1`
  have hblock : ∀ c x, x ∈ P.pumpBlock u k huk (by omega) c →
      ∃ b', u < b' ∧ b' ≤ k ∧ x = pathPos P b' + (c : ℤ) • (pathPos P j - pathPos P i) := by
    intro c x hx
    obtain ⟨ρ', hρ', rfl⟩ := pumpBlock_pos P huk (by omega) hx
    exact ⟨u + 1 + ρ', by omega, by omega, by rw [hshift]⟩
  have hinR : ∀ c b' : ℕ, 1 ≤ c → u < b' → b' ≤ k →
      ρ.ClosedRight (scale4Position (pathPos P b' + (c : ℤ) • (pathPos P j - pathPos P i)) -
        shiftPt P i j 1) := by
    intro c b' hc hb1 hb2
    apply hRt c hc
    rw [scale4_translate, add_sub_cancel_right]
    exact hsp.tiles_right (by omega) hb2
  have hei' : Adjacent (pathPos P (u + 1)) (pathPos P u) := (pathPos_adjacent P (by omega)).symm
  obtain ⟨e, he, -⟩ := Adjacent.existsUnique_direction hei'
  have hei : Position.translate e.step (P.nodes[u + 1]'(by omega)).1 =
      (P.nodes[u]'(by omega)).1 := by
    rw [← pathPos_eq_getElem P (n := u + 1) (by omega), ← pathPos_eq_getElem P (n := u) (by omega)]
    exact he.symm
  have hlab : (P.nodes[k]'(by omega)).2 e.opposite = (P.nodes[u]'(by omega)).2 e.opposite := by
    have ty := hsp.typed
    rw [pathNode_eq_getElem P (n := u) (by omega), pathNode_eq_getElem P (n := k) (by omega)] at ty
    rw [ty]
  have hprod : ProduciblePath S P := ⟨parent, hP⟩
  have h33 := h.claim33 hprod
  obtain ⟨R, hR, hanch, -⟩ := P.pumpCertificate_ray S htemperature hP u k huk (by omega) e hei hlab
    (fun c c' hcc => by
      rw [Set.disjoint_left]
      intro x hx hx'
      obtain ⟨b1, hb1, hb1', rfl⟩ := hblock c x hx
      obtain ⟨b2, hb2, hb2', e2⟩ := hblock c' _ hx'
      have e3 : pathPos P b2 + ((c' - c : ℕ) : ℤ) • (pathPos P j - pathPos P i) = pathPos P b1 := by
        have := congrArg (fun y => y - (c : ℤ) • (pathPos P j - pathPos P i)) e2
        simp only [add_sub_cancel_right] at this
        rw [this]
        funext d
        simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
        push_cast [Nat.cast_sub hcc.le]
        ring
      have hR := hinR (c' - c) b2 (by omega) hb2 hb2'
      rw [e3] at hR
      exact hP1 b1 (by omega) hb1' hR)
    (fun c hc => by
      rw [Set.disjoint_left]
      intro x hx hxs
      obtain ⟨b1, hb1, hb1', rfl⟩ := hblock c x hx
      exact not_closedRight_of_strictLeft _ (h33.1 _ hxs) (hC _ (hinR c b1 hc hb1 hb1')))
    (fun c hc => by
      rw [Set.disjoint_left]
      intro x hx ⟨n, hn, hnx⟩
      obtain ⟨b1, hb1, hb1', rfl⟩ := hblock c x hx
      rw [P.pumpWord_of_le u k huk (by omega) hn, ← pathPos_eq_getElem P (by omega)] at hnx
      have hR := hinR c b1 hc hb1 hb1'
      rw [← hnx] at hR
      by_cases hni : n ≤ i
      · exact not_closedRight_of_strictLeft _ (h33.2 n hni) (hC _ hR)
      · exact hP1 n (by omega) (by omega) hR)
  exact ⟨u, k, huk, by omega, ⟨parent, R, hR, hanch⟩, hshift⟩

end Pump

end MRW20

end Tile



end

-- source: Tile.MRW20.ShieldLemmaProof
section

namespace Tile

namespace MRW20

open Geometry Geometry.Planar ATAM ATAM.Paths

variable {Label : Type*} [DecidableEq Label]

section Step

variable {S : System 2 Label} {P : TypedPath 2 S.glue.interactionLaw} {i j k m₀ : ℕ}

/-- **Row 36b** (mrw. 1977–1993; Q4495 §3.4: the initial state may be special).  Given the
row-35 initial contact for `f₀ = L_{m₀}^←` (ordinary H4 at `(u₀, m₀, v₀)`, or a special state),
`P` pumps with vector `P_iP_j` (row 36c) or `(u₀, m₀, v₀, f₀)` is an ordinary state. -/
theorem IsShield.initial_state (htemperature : S.TemperatureOne)
    {parent : Node 2 (GluePort Label)} (hP : SeedAnchored S parent P) (h : IsShield S P i j k)
    (hm : IsDominant P i j k m₀)
    (hinit : (∃ u₀ v₀, StateContact h u₀ m₀ v₀ (initialCurve P m₀)) ∨
      ∃ u₀, SpecialState h m₀ u₀ m₀ 0 0 (initialCurve P m₀)) :
    PumpsWithVector S P i j ∨ ∃ u₀ v₀, OrdinaryState h m₀ u₀ m₀ v₀ 0 0 (initialCurve P m₀) := by
  rcases hinit with ⟨u₀, v₀, hc⟩ | ⟨u₀, hsp⟩
  · exact Or.inr ⟨u₀, v₀, ⟨h.initial_partialState hm, hc⟩⟩
  · exact Or.inl (h.special_pumps htemperature hP hm hsp)

/-- **Row 36, the macro step** (X4-1 §8, Q4499 §6: the `hstep` of
`ordinary_state_termination`).  From an ordinary state: by row 36e there is an extremal contact
`(b, t, m')` with `m ≤ m'` (row 36g); `m' = m` is Case A and pumps (row 36h); `m < m'` is Case B,
reset by row 36j (`CaseBReset`), where a special outcome pumps (row 36c). -/
theorem IsShield.ordinary_state_macro_step (htemperature : S.TemperatureOne)
    {parent : Node 2 (GluePort Label)} (hP : SeedAnchored S parent P) (h : IsShield S P i j k)
    (hm : IsDominant P i j k m₀) (hreset : CaseBReset h m₀) {u m v s : ℕ} {a : ℤ}
    {f : ℤ → Point} (hst : OrdinaryState h m₀ u m v s a f) : MacroTransition h m₀ m := by
  obtain ⟨b, t, m', hext⟩ := h.exists_extremal_contact hst.contact
  obtain ⟨hmv, hvm'⟩ := h.next_index_monotone hm hst hext
  rcases eq_or_lt_of_le (le_trans hmv hvm') with hA | hB
  · exact Or.inl (h.caseA_pumps htemperature hP hm hst hext hA.symm)
  · rcases hreset u m v s a f b t m' hst hext hB with hp | hord | ⟨u', m'', s', a', f', hsp⟩
    · exact Or.inl hp
    · exact Or.inr hord
    · exact Or.inl (h.special_pumps htemperature hP hm hsp)

/-- **Row 36** (mrw. 1923–2366): from the initial contact and the Case-B reset, `P` pumps with
vector `P_iP_j`. -/
theorem IsShield.pumps_of_init_reset (htemperature : S.TemperatureOne)
    {parent : Node 2 (GluePort Label)} (hP : SeedAnchored S parent P) (h : IsShield S P i j k)
    (hm : IsDominant P i j k m₀)
    (hinit : (∃ u₀ v₀, StateContact h u₀ m₀ v₀ (initialCurve P m₀)) ∨
      ∃ u₀, SpecialState h m₀ u₀ m₀ 0 0 (initialCurve P m₀))
    (hreset : CaseBReset h m₀) : PumpsWithVector S P i j := by
  rcases h.initial_state htemperature hP hm hinit with hp | ⟨u₀, v₀, hst⟩
  · exact hp
  · exact h.ordinary_state_termination
      (fun _ _ _ _ _ _ hst' => h.ordinary_state_macro_step htemperature hP hm hreset hst') hst

end Step

end MRW20

end Tile



end

-- source: Tile.MRW20.CaseBReset
section

namespace Tile

namespace MRW20

open Geometry Geometry.Planar ATAM ATAM.Paths

variable {Label : Type*} [DecidableEq Label]

section Defs

variable {S : System 2 Label} {P : TypedPath 2 S.glue.interactionLaw} {i j k : ℕ}

end Defs

section Assemble

variable {S : System 2 Label} {P : TypedPath 2 S.glue.interactionLaw} {i j k m₀ : ℕ}

/-- **Row 36j, Case-B reset** (Q4492 §1.7).  Lemma A gives a direct reset (ordinary or
special) or the Claim-R pattern; there Ẽ1 gives a pump (branch R3, `claimR_pump`) and `¬Ẽ1`
the continuation. -/
theorem IsShield.caseBReset_of (htemperature : S.TemperatureOne)
    {parent : Node 2 (GluePort Label)} (hP : SeedAnchored S parent P) (h : IsShield S P i j k)
    (hm : IsDominant P i j k m₀) (hD : ResetDichotomy h m₀) (hC : ClaimRContinue h m₀) :
    CaseBReset h m₀ := by
  intro u m v s a f b t m' hst hext hB
  rcases hD u m v s a f b t m' hst hext hB with hp | ⟨u', v', hst'⟩ | ⟨u', hsp⟩ |
      ⟨hbu, ht1, hmv', hmv, hL⟩
  · exact Or.inl hp
  · exact Or.inr (Or.inl ⟨u', m', v', _, _, _, hB, hst'⟩)
  · exact Or.inr (Or.inr ⟨u', m', _, _, _, hsp⟩)
  · subst hbu ht1 hmv'
    by_cases hE : NoHigherContact P i j k m m'
    · exact Or.inl (h.claimR_pump htemperature hP hm hst hext hmv hL hE)
    · rcases hC b m m' s a f hst hext hmv hL hE with hp | ⟨u₂, m₂, v₂, s₂, a₂, f₂, hv, hst₂⟩ |
          hsp
      · exact Or.inl hp
      · exact Or.inr (Or.inl ⟨u₂, m₂, v₂, s₂, a₂, f₂, by omega, hst₂⟩)
      · exact Or.inr (Or.inr hsp)

end Assemble

end MRW20

end Tile



end

-- source: Tile.MRW20.ShieldConflict
section

namespace Tile

namespace MRW20

open Geometry Geometry.Planar ATAM ATAM.Paths

open Route TwoWay

variable {Label : Type*} [DecidableEq Label]

namespace Route

/-- `EmbPt` is monotone when its position word is enlarged by a suffix. -/
theorem EmbPt.mono_prefix {r s : List (Position 2)} (hrs : r <+: s)
    {x : Point} (hx : EmbPt r x) : EmbPt s x := by
  obtain ⟨tail, htail⟩ := hrs
  rw [← htail]
  rcases hx with ⟨y, hy, hxy⟩ | ⟨e, he, t, ht, hxy⟩
  · exact Or.inl ⟨y, List.mem_append_left _ hy, hxy⟩
  · right
    obtain ⟨n, hn, rfl⟩ := Geometry.mem_zip_tail_iff.mp he
    refine ⟨(r[n], r[n + 1]), ?_, t, ht, hxy⟩
    refine Geometry.mem_zip_tail_iff.mpr ⟨n, by simp only [List.length_append]; omega, ?_⟩
    rw [List.getElem_append_left (by omega), List.getElem_append_left hn]

/-- An embedded point of an append belongs to the left word, the right word, or the single
seam bond from the last left vertex to the first right vertex. -/
theorem EmbPt.append_cases {r s : List (Position 2)} {x : Point}
    (hx : EmbPt (r ++ s) x) :
    EmbPt r x ∨ EmbPt s x ∨
      ∃ (hr : r ≠ []) (hs : s ≠ []) (t : ℕ),
        t ≤ 4 ∧ x = segPt (r.getLast hr) (s.head hs) t := by
  rcases hx with ⟨y, hy, hxy⟩ | ⟨e, he, t, ht, hxy⟩
  · rcases List.mem_append.mp hy with hy | hy
    · exact Or.inl (Or.inl ⟨y, hy, hxy⟩)
    · exact Or.inr (Or.inl (Or.inl ⟨y, hy, hxy⟩))
  · obtain ⟨n, hn, rfl⟩ := Geometry.mem_zip_tail_iff.mp he
    by_cases hleft : n + 1 < r.length
    · left
      right
      refine ⟨(r[n], r[n + 1]), Geometry.mem_zip_tail_iff.mpr ⟨n, hleft, rfl⟩,
        t, ht, ?_⟩
      rw [List.getElem_append_left (by omega), List.getElem_append_left hleft] at hxy
      exact hxy
    by_cases hseam : n + 1 = r.length
    · have hr : r ≠ [] := by
        intro hr
        simp [hr] at hseam
      have hs : s ≠ [] := by
        intro hs
        simp [hs, hseam] at hn
      right
      right
      refine ⟨hr, hs, t, ht, ?_⟩
      rw [List.getElem_append_left (by omega),
        List.getElem_append_right (by omega)] at hxy
      obtain rfl : n = r.length - 1 := by omega
      have h0 : r.length - 1 + 1 - r.length = 0 := by omega
      simp only [h0] at hxy
      rw [List.getLast_eq_getElem, List.head_eq_getElem]
      exact hxy
    · have hright : r.length ≤ n := by omega
      have hsn : n - r.length + 1 < s.length := by
        simp only [List.length_append] at hn
        omega
      right
      left
      right
      refine ⟨(s[n - r.length], s[n - r.length + 1]),
        Geometry.mem_zip_tail_iff.mpr ⟨n - r.length, hsn, rfl⟩,
        t, ht, ?_⟩
      rw [List.getElem_append_right hright,
        List.getElem_append_right (by omega)] at hxy
      simpa [show n + 1 - r.length = n - r.length + 1 by omega] using hxy

/-- Every embedded point of the normalized route is a point of the admissible route curve. -/
theorem embPt_cutRoute_routeCurve
    {S : System 2 Label} {P : TypedPath 2 S.glue.interactionLaw}
    {i j k : ℕ} (h : IsShield S P i j k) {x : Point}
    (hx : EmbPt (cutRoute h) x) : RouteCurve P i k (qStar h) x := by
  have hx' : EmbPt (route h) x := EmbPt.mono_prefix (cutRoute_prefix h) hx
  rcases hx' with ⟨y, hy, hxy⟩ | ⟨e, he, t, ht, hxy⟩
  · exact Or.inr (Or.inl ⟨y, by simpa [route] using hy, hxy⟩)
  · exact Or.inr (Or.inr (Or.inl
      ⟨e, by simpa [route] using he, t, ht, hxy⟩))

/-- The complete embedded normalized route lies in the shield workspace. -/
theorem embPt_cutRoute_closedRight
    {S : System 2 Label} {P : TypedPath 2 S.glue.interactionLaw}
    {i j k : ℕ} (h : IsShield S P i j k) {x : Point}
    (hx : EmbPt (cutRoute h) x) : h.cut.ClosedRight x :=
  (qStar_admissible h).curve x (embPt_cutRoute_routeCurve h hx)

end Route

/-- The head of a nonempty prefix of `a :: rest` is `a`. -/
theorem head_of_prefix_cons {α : Type*} {r rest : List α} {a : α} (hr : r ≠ [])
    (hpre : r <+: a :: rest) : r.head hr = a := by
  obtain ⟨tail, htail⟩ := hpre
  cases r with
  | nil => exact absurd rfl hr
  | cons x xs =>
      simp only [List.cons_append, List.cons.injEq] at htail
      exact htail.1

@[simp] theorem typedWord_positions_append
    {d : ℕ} {PortState : Type*}
    (A B : TypedWord d PortState) :
    TypedWord.positions (A ++ B) = TypedWord.positions A ++ TypedWord.positions B := by
  simp [TypedWord.positions]

@[simp] theorem typedWord_positions_translate
    {d : ℕ} {PortState : Type*} (v : Position d)
    (R : TypedWord d PortState) :
    TypedWord.positions (TypedWord.translate v R) =
      (TypedWord.positions R).map (Position.translate v) := by
  simp [TypedWord.positions, TypedWord.translate, List.map_map, Function.comp_def]

/-- Mapping the back-shifted row-34 prefix by `fwdShift` gives the actual translated prefix,
including the final conflicting vertex. -/
theorem translated_tail_prefix
    {S : System 2 Label} {P : TypedPath 2 S.glue.interactionLaw}
    {i j k : ℕ} (h : IsShield S P i j k)
    {R : TypedWord 2 (GluePort Label)} {z : Node 2 (GluePort Label)}
    (hpre : TypedWord.positions R ++
      [Position.translate (backShift P i j) z.1] <+: Route.cutRoute h) :
    TypedWord.positions
        (TypedWord.translate (fwdShift P i j) R ++ [z])
      <+: Route.translatedRoute P i j (Route.cutRoute h) := by
  obtain ⟨rest, hrest⟩ := hpre
  refine ⟨rest.map (Position.translate (fwdShift P i j)), ?_⟩
  rw [typedWord_positions_append, typedWord_positions_translate,
    typedWord_positions_singleton, Route.translatedRoute,
    ← hrest, List.map_append, List.map_append, List.map_singleton,
    Route.fwd_back]

theorem shieldMiddle_length
    {S : System 2 Label} {P : TypedPath 2 S.glue.interactionLaw}
    {i j k : ℕ} (h : IsShield S P i j k) :
    (shieldMiddle P i j).length = j - i := by
  unfold shieldMiddle
  simp only [List.length_take, List.length_drop]
  have := h.lt_len
  have := h.lt_ij
  have := h.le_jk
  omega

theorem shieldMiddle_positions_length
    {S : System 2 Label} {P : TypedPath 2 S.glue.interactionLaw}
    {i j k : ℕ} (h : IsShield S P i j k) :
    (TypedWord.positions (shieldMiddle P i j)).length = j - i := by
  rw [TypedWord.positions, List.length_map, shieldMiddle_length h]

theorem shieldMiddle_positions_getElem
    {S : System 2 Label} {P : TypedPath 2 S.glue.interactionLaw}
    {i j k : ℕ} (h : IsShield S P i j k) {n : ℕ}
    (hn : n < (TypedWord.positions (shieldMiddle P i j)).length) :
    (TypedWord.positions (shieldMiddle P i j))[n] = pathPos P (i + 1 + n) := by
  have hn' : n < j - i := by
    rwa [shieldMiddle_positions_length h] at hn
  have hk := h.lt_len
  have hjk := h.le_jk
  have key : ∀ (L : List (Position 2)),
      L = ((P.nodes.drop (i + 1)).take (j - i)).map Prod.fst → ∀ hL : n < L.length,
        L[n] = pathPos P (i + 1 + n) := by
    rintro L rfl hL
    simp only [List.getElem_map, List.getElem_take, List.getElem_drop]
    rw [pathPos_eq_getElem P (by omega)]
  exact key _ rfl hn

/-- The position word of `P_{i+1..j}` is nonempty. -/
theorem shieldMiddle_positions_ne_nil
    {S : System 2 Label} {P : TypedPath 2 S.glue.interactionLaw}
    {i j k : ℕ} (h : IsShield S P i j k) :
    TypedWord.positions (shieldMiddle P i j) ≠ [] := by
  have := h.lt_ij
  rw [List.ne_nil_iff_length_pos, shieldMiddle_positions_length h]
  omega

/-- The final position of `P_{i+1..j}` is `P_j`. -/
theorem shieldMiddle_positions_last
    {S : System 2 Label} {P : TypedPath 2 S.glue.interactionLaw}
    {i j k : ℕ} (h : IsShield S P i j k) :
    (TypedWord.positions (shieldMiddle P i j)).getLast
      (shieldMiddle_positions_ne_nil h) = pathPos P j := by
  have := h.lt_ij
  rw [List.getLast_eq_getElem, shieldMiddle_positions_getElem h]
  congr 1
  rw [shieldMiddle_positions_length h]
  omega

/-- The original prefix through `j` factors through the prefix through `i` and the middle word. -/
theorem IsShield.prefix_middle_nodes
    {S : System 2 Label} {P : TypedPath 2 S.glue.interactionLaw}
    {i j k : ℕ} (h : IsShield S P i j k) :
    P.nodes.take (i + 1) ++ shieldMiddle P i j = P.nodes.take (j + 1) := by
  have := h.lt_ij
  unfold shieldMiddle
  rw [← List.take_add]
  congr 1
  omega

/-- Every micro point of the fixed source block is on the shield cut.  The strict hypothesis
`j < k` is exactly what makes the whole seam bond `P_j P_{j+1}` part of the cut rather than
only its first half. -/
theorem IsShield.embPt_shieldMiddle_closedRight
    {S : System 2 Label} {P : TypedPath 2 S.glue.interactionLaw}
    {i j k : ℕ} (h : IsShield S P i j k) (hjk : j < k)
    {x : Point} (hx : Route.EmbPt (TypedWord.positions (shieldMiddle P i j)) x) :
    h.cut.ClosedRight x := by
  have hk := h.lt_len
  have hij := h.lt_ij
  have hlen := shieldMiddle_positions_length h
  rcases hx with ⟨y, hy, hxy⟩ | ⟨e, he, t, ht, hxy⟩
  · obtain ⟨n, hn, rfl⟩ := List.mem_iff_getElem.mp hy
    rw [shieldMiddle_positions_getElem h hn, ← embPt_tile P (by omega)] at hxy
    rw [hxy]
    exact Or.inl (h.onCut_embPt (by omega) (by omega))
  · obtain ⟨n, hn, rfl⟩ := Geometry.mem_zip_tail_iff.mp he
    dsimp only at hxy
    rw [shieldMiddle_positions_getElem h (by omega),
      shieldMiddle_positions_getElem h hn, show i + 1 + (n + 1) = i + 1 + n + 1 by omega,
      ← embPt_bond P (by omega) ht] at hxy
    rw [hxy]
    exact Or.inl (h.onCut_embPt (by omega) (by omega))

/-- The translated conflict tail is nonempty because it ends in the appended conflicting node. -/
theorem translated_tail_positions_ne_nil
    {law : Model.InteractionLaw (GluePort Label)}
    (P : TypedPath 2 law) (i j : ℕ)
    (R : TypedWord 2 (GluePort Label)) (z : Node 2 (GluePort Label)) :
    TypedWord.positions
      (TypedWord.translate (fwdShift P i j) R ++ [z]) ≠ [] := by
  simp

/-- The first position of the translated conflict tail is `P_{j+1}`. -/
theorem translated_tail_positions_head
    {S : System 2 Label} {P : TypedPath 2 S.glue.interactionLaw}
    {i j k : ℕ} (h : IsShield S P i j k)
    {R : TypedWord 2 (GluePort Label)} {z : Node 2 (GluePort Label)}
    (hpre : TypedWord.positions R ++
      [Position.translate (backShift P i j) z.1] <+: Route.cutRoute h) :
    (TypedWord.positions
      (TypedWord.translate (fwdShift P i j) R ++ [z])).head
        (translated_tail_positions_ne_nil P i j R z) = pathPos P (j + 1) := by
  have htail := translated_tail_prefix h hpre
  obtain ⟨rest, hroute⟩ := Route.fwd_head h
  rw [hroute] at htail
  exact head_of_prefix_cons _ htail

/-- Both arms of the repaired row-34 conflict produce the branch-sensitive workspace witness.
The theorem is scoped to `j < k`, the only branch in which row 34 is called by the final
Shield-Lemma assembly. -/
theorem shieldConflictWitness_of_routeConflict
    {S : System 2 Label} {P : TypedPath 2 S.glue.interactionLaw}
    {i j k : ℕ} (h : IsShield S P i j k) (hjk : j < k)
    (h33 : Route.TranslatedRouteInD h)
    {parent : Node 2 (GluePort Label)}
    {R : TypedWord 2 (GluePort Label)}
    (hc : TwoWay.RouteConflict h parent R) : ShieldConflictWitness h := by
  have hk := h.lt_len
  have hij := h.lt_ij
  rcases hc with
    ⟨z, W, hW, hWnodes, hpre, _hzC, a, haLo, haHi, hpos, htype⟩ |
    ⟨z, W, hW, hWnodes, hpre, _hzD, b, hbLo, hbHi, hpos, htype⟩
  · refine ⟨R ++ [z], ?_, parent, W, hW, ?_, z, by simp, a,
      haLo, haHi, hpos, htype⟩
    · intro x hx
      have hword : TypedWord.positions (R ++ [z]) <+: Route.cutRoute h := by
        simpa using hpre
      exact Route.embPt_cutRoute_closedRight h
        (Route.EmbPt.mono_prefix hword hx)
    · simpa [List.append_assoc] using hWnodes
  · let M : TypedWord 2 (GluePort Label) := shieldMiddle P i j
    let T : TypedWord 2 (GluePort Label) :=
      TypedWord.translate (fwdShift P i j) R ++ [z]
    have htail : TypedWord.positions T <+:
        Route.translatedRoute P i j (Route.cutRoute h) := by
      dsimp only [T]
      exact translated_tail_prefix h hpre
    have hMne : TypedWord.positions M ≠ [] := by
      dsimp only [M]
      exact shieldMiddle_positions_ne_nil h
    have hTne : TypedWord.positions T ≠ [] := by
      dsimp only [T]
      exact translated_tail_positions_ne_nil P i j R z
    have hMlast : (TypedWord.positions M).getLast hMne = pathPos P j := by
      dsimp only [M]
      exact shieldMiddle_positions_last h
    have hThead : (TypedWord.positions T).head hTne = pathPos P (j + 1) := by
      dsimp only [T]
      exact translated_tail_positions_head h hpre
    refine ⟨M ++ T, ?_, parent, W, hW, ?_, z, ?_, b,
      by omega, hbHi, hpos, htype⟩
    · intro x hx
      rw [typedWord_positions_append] at hx
      rcases Route.EmbPt.append_cases hx with hM | hT |
          ⟨hMne', hTne', t, ht, hseam⟩
      · dsimp only [M] at hM
        exact h.embPt_shieldMiddle_closedRight hjk hM
      · exact h.regionD_subset (h33.pts x
          (Route.EmbPt.mono_prefix htail hT))
      · have hlast : (TypedWord.positions M).getLast hMne' = pathPos P j := by
          simpa using hMlast
        have hhead : (TypedWord.positions T).head hTne' = pathPos P (j + 1) := by
          simpa using hThead
        rw [hlast, hhead, ← embPt_bond P (by omega) ht] at hseam
        rw [hseam]
        exact Or.inl (h.onCut_embPt (by omega) (by omega))
    · calc
        W.nodes = P.nodes.take (j + 1) ++
            TypedWord.translate (fwdShift P i j) R ++ [z] := hWnodes
        _ = P.nodes.take (j + 1) ++ T := by
          dsimp only [T]
          simp only [List.append_assoc]
        _ = (P.nodes.take (i + 1) ++ M) ++ T := by
          rw [show P.nodes.take (i + 1) ++ M = P.nodes.take (j + 1) by
            dsimp only [M]
            exact h.prefix_middle_nodes]
        _ = P.nodes.take (i + 1) ++ (M ++ T) := by
          simp only [List.append_assoc]
    · dsimp only [M, T]
      simp

/-- The canonical micro-walk of the prefix and of the path agree through the midpoint of
glue `k`. -/
theorem IsShield.microWalk_take_pt_eq
    {S : System 2 Label} {P : TypedPath 2 S.glue.interactionLaw}
    {i j k : ℕ} (h : IsShield S P i j k) {t : ℕ} (ht : t ≤ 4 * k + 2) :
    MicroPath.pt (microWalk (positionPath (P.take (k + 2) (by have := h.lt_len; omega)))) t =
      MicroPath.pt (microWalk (positionPath P)) t := by
  have hk := h.lt_len
  have hQlen : (P.take (k + 2) (by omega)).nodes.length = k + 2 := by simp; omega
  have hsplit : t = 4 * (t / 4) + t % 4 := (Nat.div_add_mod t 4).symm
  rw [hsplit,
    microWalk_glue (positionPath (P.take (k + 2) (by omega)))
      (by rw [positionPath_length, hQlen]; omega) (by omega),
    microWalk_glue (positionPath P) (by rw [positionPath_length]; omega) (by omega),
    positionPath_vertexAt (P.take (k + 2) (by omega)) (by rw [hQlen]; omega),
    positionPath_vertexAt (P.take (k + 2) (by omega)) (by rw [hQlen]; omega),
    positionPath_vertexAt P (by omega), positionPath_vertexAt P (by omega),
    pathPos_take P _ (by omega) (by omega), pathPos_take P _ (by omega) (by omega)]

theorem twoEndedCut_ext {A B : TwoEndedCut} (h1 : A.core = B.core) (h2 : A.d0 = B.d0)
    (h3 : A.d1 = B.d1) : A = B := by
  cases A; cases B
  simp only at h1 h2 h3
  subst h1 h2 h3
  rfl

theorem latticePath_ext {A B : LatticePath 2} (h : A.vertices = B.vertices) : A = B := by
  cases A; cases B
  simp only at h
  subst h
  rfl

/-- **The shield cut is unchanged by the prefix reduction** (row 17): the core of the cut of
`P_{0..k+1}` is the micro walk between the midpoints of glues `i` and `k`, which only reads
`P_{i..k+1}`. -/
theorem IsShield.cut_take_eq
    {S : System 2 Label} {P : TypedPath 2 S.glue.interactionLaw}
    {i j k : ℕ} (h : IsShield S P i j k) : (h.take).cut = h.cut := by
  have hk := h.lt_len
  have hik := h.lt_ik
  refine twoEndedCut_ext (latticePath_ext ?_) rfl rfl
  have hA := (h.take).cut.core.length_eq
  have hB := h.cut.core.length_eq
  have hmA : (h.take).cut.core.len = 4 * (k - i) := (h.take).cut_m
  have hmB : h.cut.core.len = 4 * (k - i) := h.cut_m
  apply List.ext_getElem (by omega)
  intro n h1 h2
  apply Point.ofPosition_injective
  rw [← (h.take).cut.core.vertexAt_eq h1, ← h.cut.core.vertexAt_eq h2]
  change MicroPath.pt (glueCore (positionPath (P.take (k + 2) (by omega)))
      (h.take).lt_ik.le (h.take).len_pos) n =
    MicroPath.pt (glueCore (positionPath P) h.lt_ik.le h.len_pos) n
  rw [glueCore_pt _ _ _ (by omega), glueCore_pt _ _ _ (by omega)]
  exact h.microWalk_take_pt_eq (by omega)

/-- Taking the prefix through `k+1` and then taking the prefix through `i` gives the original prefix
through `i`. -/
theorem IsShield.take_take_nodes
    {S : System 2 Label} {P : TypedPath 2 S.glue.interactionLaw}
    {i j k : ℕ} (h : IsShield S P i j k) :
    (P.take (k + 2) (by omega)).nodes.take (i + 1) =
      P.nodes.take (i + 1) := by
  have := h.lt_ik
  simp only [TypedPath.take_nodes, List.take_take]
  congr 1
  omega

/-- F2: a local witness for the prefix `P_{0..k+1}` is the same local witness for `P`. -/
theorem IsShield.shieldConflictWitness_of_take
    {S : System 2 Label} {P : TypedPath 2 S.glue.interactionLaw}
    {i j k : ℕ} (h : IsShield S P i j k)
    (hw : ShieldConflictWitness (h.take)) : ShieldConflictWitness h := by
  rcases hw with
    ⟨Q, hQ, parent, W, hW, hWnodes, z, hz, r,
      hrLo, hrHi, hpos, htype⟩
  refine ⟨Q, ?_, parent, W, hW, ?_, z, hz, r,
    hrLo, hrHi, ?_, ?_⟩
  · intro x hx
    rw [← h.cut_take_eq]
    exact hQ x hx
  · calc
      W.nodes = (P.take (k + 2) (by omega)).nodes.take (i + 1) ++ Q := hWnodes
      _ = P.nodes.take (i + 1) ++ Q := by rw [h.take_take_nodes]
  · rw [pathPos_take P (by omega) (by omega)
      (by have := h.lt_len; omega)] at hpos
    exact hpos
  · rw [pathNode_take P (by omega) (by omega)
      (by have := h.lt_len; omega)] at htype
    exact htype

end MRW20

end Tile



end

-- source: Tile.MRW20.ResetClaimR
section

namespace Tile

namespace MRW20

open Geometry Geometry.Planar ATAM ATAM.Paths

variable {Label : Type*} [DecidableEq Label]

section Defs

variable {law : Model.InteractionLaw (GluePort Label)}

end Defs

section Extremal2

variable {S : System 2 Label} {P : TypedPath 2 S.glue.interactionLaw} {i j k : ℕ}

end Extremal2

section Confine

variable {S : System 2 Label} {P : TypedPath 2 S.glue.interactionLaw} {i j k m₀ u m v s : ℕ}
  {a : ℤ} {f : ℤ → Point}

end Confine

section Second

variable {S : System 2 Label} {P : TypedPath 2 S.glue.interactionLaw} {i j k m₀ u m v s : ℕ}
  {a : ℤ} {f : ℤ → Point}

end Second

section Reset2

open Tile.MRW20.Route Tile.MRW20.TwoWay Tile.MRW20.Init

variable {S : System 2 Label} {P : TypedPath 2 S.glue.interactionLaw} {i j k m₀ : ℕ}

end Reset2

/-- **Row 36j, both geometric parts** (`ResetPartsFullStatement`), unconditionally: Lemma A
(`resetDichotomy_of_route`) and Claim R continued (`claimRContinue_of_route`). -/
theorem resetPartsFullStatement : ResetPartsFullStatement Label :=
  _root_.MRW20.shield_reset

end MRW20

end Tile



end

-- source: Tile.MRW20.ShieldLemmaFull
section

namespace Tile

namespace MRW20

open Geometry Geometry.Planar ATAM ATAM.Paths

variable {Label : Type*} [DecidableEq Label]

section Adapters

variable {S : System 2 Label} {P : TypedPath 2 S.glue.interactionLaw} {i j k : ℕ}

/-- A full agreeing route word forces the canonical clean prefix to be full (public copy of
`InitBridge.initBridge_cleanPrefix_eq`). -/
theorem cleanPrefix_eq_of_full_word (h : IsShield S P i j k) {R : TypedWord 2 (GluePort Label)}
    (hpos : TypedWord.positions R = Route.cutRoute h)
    (hagrees : ∀ n ∈ R, TwoWay.AgreesBoth P i j k n) :
    TwoWay.cleanPrefix h = Route.cutRoute h := by
  classical
  by_contra hne
  obtain ⟨x, rest, hr, hc⟩ := TwoWay.exists_first_conflict h hne
  have hx : x ∈ TypedWord.positions R := by
    rw [hpos, hr]
    simp
  obtain ⟨n, hn, rfl⟩ := TypedWord.mem_positions.mp hx
  rcases hc with ⟨a, b, ha1, ha2, hb1, hb2, ha, hb, hneType⟩
  have hA : (pathNode P a).2 = n.2 := (hagrees n hn).1 a ha1 ha2 ha
  have hB : (pathNode P b).2 = n.2 := (hagrees n hn).2 b hb1 hb2 hb
  exact hneType (hA.trans hB.symm)

/-- Claim 3.15's ordinary/special alternatives as the induction's initial contact or special
state (public copy of `InitBridge.initBridge_contact_or_special`). -/
theorem contact_or_special_of_full_word (h : IsShield S P i j k)
    {parent : Node 2 (GluePort Label)} (hP : SeedAnchored S parent P)
    (hlen : P.nodes.length = k + 2) (hjk : j < k) {m₀ : ℕ} (hm : IsDominant P i j k m₀)
    (h33 : Route.TranslatedRouteInD h) (hfull : TwoWay.cleanPrefix h = Route.cutRoute h) :
    (∃ u₀ v₀, StateContact h u₀ m₀ v₀ (initialCurve P m₀)) ∨
      ∃ u₀, SpecialState h m₀ u₀ m₀ 0 0 (initialCurve P m₀) := by
  obtain ⟨b, a, u₀, v₀, hab, hb, hlo, hum, hmv, hvk,
      hrun, hbam, hshift, hseam, hcontact, huniq, hnc, hcases⟩ :=
    Init.claim315 h hP hlen hjk hm h33 hfull
  have htyped : (pathNode P u₀).2 = (pathNode P v₀).2 := by
    have := congrArg Prod.snd hseam
    exact this
  have hshift1 : shiftPt P i j 1 = scale4Position (Route.fwdShift P i j) := by
    simp only [shiftPt, scale4Position, Route.fwdShift, Pi.sub_apply, one_mul]
  have hboundary : ∀ x, StateBoundaryPoint P k m₀ (initialCurve P m₀) x →
      Init.InitBoundaryPoint P k m₀ x := by
    intro x hx
    rcases hx with ⟨z, hz, rfl⟩ | hrest
    · exact Or.inl ⟨rfl, by simp only [initialCurve]; omega⟩
    · exact Or.inr hrest
  rcases hcases with ⟨hcut, hbdry⟩ | ⟨hvk_eq, hnext, hcut, hbdry⟩
  · refine Or.inl ⟨u₀, v₀, ?_⟩
    refine
      { lo := hlo
        um := hum.le
        mv := hmv
        hi := hvk
        shift := hshift
        typed := htyped
        cut_once := ?_
        bdry_once := ?_ }
    · rintro x ⟨t, ht1, ht2, rfl⟩ hon
      rw [hshift1] at hon ⊢
      exact hcut t ht1 ht2 hon
    · rintro x ⟨t, ht1, ht2, rfl⟩ hbd
      rw [hshift1] at hbd ⊢
      exact hbdry t ht1 ht2 (hboundary _ hbd)
  · refine Or.inr ⟨u₀, ?_⟩
    refine
      { toPartialState := h.initial_partialState hm
        lo := hlo
        um := hum.le
        m_le_k := hm.eligible.hi
        shift_k := by simpa only [hvk_eq] using hshift
        typed := by simpa only [hvk_eq] using htyped
        shift_k1 := ?_
        cut_half := ?_
        bdry_half := ?_ }
    · funext c
      have he := congrFun hnext c
      simp only [Position.translate, Route.fwdShift, Pi.add_apply, Pi.sub_apply] at he ⊢
      omega
    · rintro x ⟨t, ht1, ht2, rfl⟩ hon
      rw [hshift1] at hon ⊢
      exact hcut t ht1 ht2 hon
    · rintro x ⟨t, ht1, ht2, rfl⟩ hbd
      rw [hshift1] at hbd ⊢
      exact hbdry t ht1 ht2 (hboundary _ hbd)

/-- A pump with the shield vector on the prefix `P_{0..k+1}` is one on `P` (row 17). -/
theorem pumpsWithVector_of_take (h : IsShield S P i j k)
    (hp : PumpsWithVector S (P.take (k + 2) (by have := h.lt_len; omega)) i j) :
    PumpsWithVector S P i j := by
  have hk := h.lt_len
  have hij := h.lt_ij
  have hjk := h.le_jk
  have hlen : (P.take (k + 2) (by omega)).nodes.length = k + 2 := by simp; omega
  rcases hp with ⟨p, q, hpq, hq, hpump, hvec⟩
  have hq' : q < k + 2 := by rw [hlen] at hq; exact hq
  refine ⟨p, q, hpq, by omega, pumpsAt_of_take P _ hpq hq hpump, ?_⟩
  rw [pathPos_take P _ hq' (by omega), pathPos_take P _ (by omega : p < k + 2) (by omega),
    pathPos_take P _ (by omega : j < k + 2) (by omega),
    pathPos_take P _ (by omega : i < k + 2) (by omega)] at hvec
  exact hvec

end Adapters

/-- **Lemma 3.1, repaired (S43), from row 33.**  Row 34 is run once on the prefix: its conflict
arm gives the workspace conflict witness (F1, F2); its common-route arm runs Claim 3.15 and the
shield induction to a pump with vector `P_iP_j`.  No `FragilePath` case split. -/
theorem shieldLemmaFull_of_rows
    (hD : ∀ (S : System 2 Label), S.TemperatureOne → ∀ (parent : Node 2 (GluePort Label))
      (P : TypedPath 2 S.glue.interactionLaw), SeedAnchored S parent P →
      ∀ i j k (h : IsShield S P i j k), P.nodes.length = k + 2 → j < k →
        Route.TranslatedRouteInD h) :
    ShieldLemmaFullStatement Label := by
  intro S htemperature P hP i j k h
  have hk := h.lt_len
  obtain ⟨hQP, hQ, -, -, -, -⟩ := shield_prefix_wlog hP h
  have hlen : (P.take (k + 2) (by omega)).nodes.length = k + 2 := by simp; omega
  obtain ⟨parent, hQa⟩ := hQP
  rcases eq_or_lt_of_le h.le_jk with hjk | hjk
  · obtain ⟨hij, hj, hpump⟩ := hQ.claim311 htemperature hQa hjk
    exact Or.inl (pumpsWithVector_of_take h ⟨i, j, hij, hj, hpump, rfl⟩)
  · have h33 : Route.TranslatedRouteInD hQ := hD S htemperature parent _ hQa i j k hQ hlen hjk
    obtain ⟨R, -, hagrees, ⟨Wi, hWi, hWi'⟩, ⟨Wj, hWj, hWj'⟩, hcases⟩ :=
      TwoWay.common_route_or_conflict htemperature hQa hQ h33
    rcases hcases with hpos | ⟨-, hconflict, -⟩
    · -- the common-route arm: Claim 3.15 and the shield induction
      have hfull : TwoWay.cleanPrefix hQ = Route.cutRoute hQ :=
        cleanPrefix_eq_of_full_word hQ hpos hagrees
      have hR : CommonRoute hQ := by
        refine ⟨R, hpos, ?_, ?_, ⟨parent, Wi, hWi, hWi'⟩, ⟨parent, Wj, hWj, hWj'⟩⟩
        · intro n hn r hr1 hr2 hnr
          exact ((hagrees n hn).1 r hr1 hr2 hnr.symm).symm
        · intro n hn r hr1 hr2 hnr
          refine ((hagrees n hn).2 r hr1 hr2 ?_).symm
          rw [hnr]
          funext c
          simp only [Position.translate, Route.backShift, Pi.add_apply, Pi.sub_apply]
          omega
      obtain ⟨m₀, hm⟩ := hQ.exists_dominant
      have hinit := contact_or_special_of_full_word hQ hQa hlen hjk hm h33 hfull
      obtain ⟨hresetD, hcontinue⟩ :=
        resetPartsFullStatement S htemperature parent _ hQa i j k hQ hlen hjk h33 hR m₀ hm
      exact Or.inl (pumpsWithVector_of_take h (hQ.pumps_of_init_reset htemperature hQa hm hinit
        (hQ.caseBReset_of htemperature hQa hm hresetD hcontinue)))
    · -- the conflict arm: keep the actual row-34 conflict
      exact Or.inr (h.shieldConflictWitness_of_take
        (shieldConflictWitness_of_routeConflict hQ hjk h33 hconflict))

end MRW20

end Tile



end

theorem solution.{u} {Label : Type u} [DecidableEq Label] :
    ∀ (S : Tile.ATAM.System 2 Label), S.TemperatureOne →
      ∀ (P : Tile.ATAM.Paths.TypedPath 2 S.glue.interactionLaw), Tile.MRW20.ProduciblePath S P →
        ∀ (i j k : ℕ) (h : Tile.MRW20.IsShield S P i j k),
          (∃ (p q : ℕ) (hpq : p < q) (hq : q < P.nodes.length),
              Tile.MRW20.PumpsAt S P p q hpq hq ∧
                Tile.MRW20.pathPos P q - Tile.MRW20.pathPos P p =
                  Tile.MRW20.pathPos P j - Tile.MRW20.pathPos P i) ∨
            ∃ Q : Tile.ATAM.Paths.TypedWord 2 (Tile.ATAM.GluePort Label),
              (∀ x, Tile.MRW20.Route.EmbPt (Tile.ATAM.Paths.TypedWord.positions Q) x →
                  h.cut.ClosedRight x) ∧
              ∃ (parent : Tile.ATAM.Paths.Node 2 (Tile.ATAM.GluePort Label))
                (W : Tile.ATAM.Paths.TypedPath 2 S.glue.interactionLaw),
                Tile.ATAM.Paths.SeedAnchored S parent W ∧
                W.nodes = P.nodes.take (i + 1) ++ Q ∧
                ∃ z ∈ Q, ∃ r, i + 1 ≤ r ∧ r ≤ k ∧
                  z.1 = Tile.MRW20.pathPos P r ∧ z.2 ≠ (Tile.MRW20.pathNode P r).2 :=
  Tile.MRW20.shieldLemmaFull_of_rows MRW20.claim_3_13
