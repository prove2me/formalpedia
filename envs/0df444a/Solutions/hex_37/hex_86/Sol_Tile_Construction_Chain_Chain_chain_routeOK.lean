-- Prove2me | solution 1 for Tile.Construction.Chain.Chain.chain_routeOK
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-25T04:09:13.555802+00:00
-- url     : https://prove2.me/submissions/a5cc69f0-353f-4a41-a1a2-7c8a4d74cb27

import Definitions.hex_9c.hex_c0.Def_Tile_Construction_Chain_Chain
import Definitions.hex_ad.hex_ac.Def_Tile_Geometry_SegmentCorners
import Definitions.hex_45.hex_8d.Def_Tile_Construction_Probe_Probe

set_option autoImplicit false
set_option relaxedAutoImplicit false

-- source: Tile.Geometry.Segments
section

set_option autoImplicit false

namespace Tile.Geometry.Segments

theorem signedStep_injective (a d : Int) :
    Function.Injective
      (fun i : Nat => a + (if 0 < d then 1 else -1) * ((i + 1 : Nat) : Int)) := by
  intro i j h
  by_cases hd : 0 < d <;> simp [hd] at h
  all_goals omega

/-- Every half-open source segment is injective as a list of cells. This is an
affine-coordinate argument and does not enumerate either endpoints or cells. -/
theorem axisSegment_nodup (a b : Pt) : (axisSegment a b).Nodup := by
  dsimp only [axisSegment]
  by_cases hx : (b.1 - a.1 != 0) = true
  · simp only [hx, ite_true, ite_false]
    refine List.Nodup.map ?_ List.nodup_range
    intro i j h
    exact signedStep_injective a.1 (b.1 - a.1) (congrArg Prod.fst h)
  · simp only [hx, ite_false]
    by_cases hy : (b.2.1 - a.2.1 != 0) = true
    · simp only [hy, ite_true, ite_false]
      refine List.Nodup.map ?_ List.nodup_range
      intro i j h
      exact signedStep_injective a.2.1 (b.2.1 - a.2.1)
        (congrArg (fun q : Pt => q.2.1) h)
    · simp only [hy, ite_true, ite_false]
      refine List.Nodup.map ?_ List.nodup_range
      intro i j h
      exact signedStep_injective a.2.2 (b.2.2 - a.2.2)
        (congrArg (fun q : Pt => q.2.2) h)

/-- A separation of segment boxes excludes every shared source cell. -/
theorem axisSegment_disjoint (ab cd : Pt × Pt) (h : SegmentApart ab cd) :
    List.Disjoint (axisSegment ab.1 ab.2) (axisSegment cd.1 cd.2) := by
  apply List.disjoint_left.mpr
  intro q hq hr
  have hq := axisSegment_inHalfBox ab.1 ab.2 q hq
  have hr := axisSegment_inHalfBox cd.1 cd.2 q hr
  unfold InBox at hq hr
  unfold SegmentApart BoxesApart at h
  rcases h with h | h | h | h | h | h <;> omega

/-- Pairwise source-segment separation plus each segment's affine injectivity
proves that the full interpolated path has no repeated cell. -/
theorem pairSegments_nodup (segments : List (Pt × Pt))
    (h : segments.Pairwise SegmentApart) :
    (segments.flatMap (fun ab => axisSegment ab.1 ab.2)).Nodup := by
  rw [List.nodup_flatMap]
  exact ⟨fun ab _ => axisSegment_nodup ab.1 ab.2,
    h.imp (fun {ab cd} hab => axisSegment_disjoint ab cd hab)⟩

/-- The polyline through `a, b, …`: `a`, the segment to `b`, then the polyline from `b` without
its first cell (the recursive form of the source geometries' `polyline`). -/
theorem polyline_cons_cons (a b : Pt) (rest : List Pt) :
    polyline (a :: b :: rest) = a :: axisSegment a b ++ (polyline (b :: rest)).drop 1 := rfl

theorem covers_single (e : Pt) : Covers [e] [(e, e)] := by
  intro q hq
  rw [List.mem_singleton] at hq
  rw [hq]
  exact ⟨(e, e), List.mem_singleton_self _, inBox_self e⟩

theorem notMem_of_covers {L : List Pt} {bs : List (Pt × Pt)} (hc : Covers L bs) {e : Pt}
    (h : PointOff e bs) : e ∉ L := by
  intro he
  obtain ⟨bx, hbx, hin⟩ := hc e he
  exact h bx hbx hin

/-- **A polyline has no repeated cell** if its segment boxes are pairwise apart and its first
corner lies in none of them. -/
theorem nodup_polyline {a : Pt} {rest : List Pt} (h : (segPairs a rest).Pairwise SegmentApart)
    (ha : PointOff a ((segPairs a rest).map (fun ab => (firstStep ab.1 ab.2, ab.2)))) :
    (polyline (a :: rest)).Nodup := by
  simp only [polyline]
  refine List.nodup_cons.mpr ⟨notMem_of_covers (covers_polyFrom a rest) ha, ?_⟩
  rw [polyFrom_eq_flatMap]
  exact pairSegments_nodup _ h

theorem inBox_joinBox_left {a b : Pt × Pt} {q : Pt} (h : InBox a.1 a.2 q) :
    InBox (joinBox a b).1 (joinBox a b).2 q := by
  unfold InBox at h ⊢
  simp only [joinBox]
  omega

theorem inBox_joinBox_right {a b : Pt × Pt} {q : Pt} (h : InBox b.1 b.2 q) :
    InBox (joinBox a b).1 (joinBox a b).2 q := by
  unfold InBox at h ⊢
  simp only [joinBox]
  omega

theorem inBox_hull : ∀ (bs : List (Pt × Pt)) (b : Pt × Pt), b ∈ bs → ∀ q : Pt,
    InBox b.1 b.2 q → InBox (hull bs).1 (hull bs).2 q
  | [], _, hb, _, _ => by simp at hb
  | [c], b, hb, q, h => by
    rw [List.mem_singleton] at hb
    rw [hb] at h
    exact h
  | c :: d :: rest, b, hb, q, h => by
    rcases List.mem_cons.mp hb with hb | hb
    · rw [hb] at h
      exact inBox_joinBox_left h
    · exact inBox_joinBox_right (inBox_hull (d :: rest) b hb q h)

theorem inBox_shift {b : Pt × Pt} {q : Pt} (vx vy vz : Int) (h : InBox b.1 b.2 q) :
    InBox (shiftBox vx vy vz b).1 (shiftBox vx vy vz b).2 (shiftPt vx vy vz q) := by
  unfold InBox at h ⊢
  simp only [shiftBox, shiftPt]
  omega

theorem false_of_apart {s t : Pt × Pt} {q : Pt} (h : BoxesApart s.1 s.2 t.1 t.2)
    (h1 : InBox s.1 s.2 q) (h2 : InBox t.1 t.2 q) : False := by
  unfold BoxesApart at h
  unfold InBox at h1 h2
  omega

/-- **No shifted hit from clipped boxes.** -/
theorem apart_of_clip {A B : List Pt} {S T : List (Pt × Pt)} (hA : Covers A S)
    (hB : Covers B T) {vx vy vz : Int} (h : ClipApart S T vx vy vz) :
    ∀ c ∈ A, ∀ c' ∈ B,
      ¬(c.1 = c'.1 + vx ∧ c.2.1 = c'.2.1 + vy ∧ c.2.2 = c'.2.2 + vz) := by
  intro c hc c' hc' heq
  obtain ⟨s, hs, h1⟩ := hA c hc
  obtain ⟨t, ht, h2⟩ := hB c' hc'
  obtain ⟨e1, e2, e3⟩ := heq
  have hcq : shiftPt vx vy vz c' = c :=
    Prod.ext (by simp only [shiftPt]; omega)
      (Prod.ext (by simp only [shiftPt]; omega) (by simp only [shiftPt]; omega))
  have h2' : InBox (shiftBox vx vy vz t).1 (shiftBox vx vy vz t).2 c :=
    hcq ▸ inBox_shift vx vy vz h2
  have hT : InBox (shiftBox vx vy vz (hull T)).1 (shiftBox vx vy vz (hull T)).2 c :=
    hcq ▸ inBox_shift vx vy vz (inBox_hull T t ht c' h2)
  have hS : InBox (hull S).1 (hull S).2 c := inBox_hull S s hs c h1
  by_cases hsa : BoxesApart s.1 s.2 (shiftBox vx vy vz (hull T)).1 (shiftBox vx vy vz (hull T)).2
  · exact false_of_apart hsa h1 hT
  by_cases hta : BoxesApart (shiftBox vx vy vz t).1 (shiftBox vx vy vz t).2 (hull S).1 (hull S).2
  · exact false_of_apart hta h2' hS
  have hs' : s ∈ meets (shiftBox vx vy vz (hull T)) S := by
    simp [meets, hs, hsa]
  have ht' : shiftBox vx vy vz t ∈ meets (hull S) (T.map (shiftBox vx vy vz)) := by
    simp only [meets, List.mem_filter, List.mem_map]
    exact ⟨⟨t, ht, rfl⟩, by simp [hta]⟩
  exact false_of_apart (h s hs' _ ht') h1 h2'

end Tile.Geometry.Segments



end

-- source: Tile.Geometry.SegmentCorners
section

set_option autoImplicit false

namespace Tile.Geometry.SegmentCorners

open Tile.Geometry.Segments (Pt axisSegment polyFrom polyline InReg)

theorem axis_indexed_last (f : ℕ → Pt) (n : ℕ) :
    (f 0 :: (List.range n).map (fun i => f (i + 1))).getLast? = some (f n) := by
  have h : f 0 :: (List.range n).map (fun i => f (i + 1)) = (List.range (n + 1)).map f := by
    simp [List.range_succ_eq_map, List.map_map, Function.comp_def]
  rw [h]
  simp [List.getLast?_map, List.getLast?_range]

theorem axis_step_endpoint (a b : ℤ) :
    a + (if 0 < b - a then 1 else -1) * ((b - a).natAbs : ℤ) = b := by
  by_cases hp : 0 < b - a
  · rw [if_pos hp, one_mul, Int.natAbs_of_nonneg (by omega)]
    omega
  · rw [if_neg hp, neg_one_mul, ← Int.natAbs_neg, Int.natAbs_of_nonneg (by omega)]
    omega

/-- **An axis segment between aligned corners ends at the second corner.** -/
theorem axisSegment_last (a b : Pt) (ha : CornerAligned a b) :
    (a :: axisSegment a b).getLast? = some b := by
  simp only [axisSegment, bne_iff_ne]
  split
  next hx =>
    have hy : a.2.1 = b.2.1 := by unfold CornerAligned at ha; omega
    have hz : a.2.2 = b.2.2 := by unfold CornerAligned at ha; omega
    have h := axis_indexed_last
      (fun i => (a.1 + (if 0 < b.1 - a.1 then 1 else -1) * (i : ℤ), a.2.1, a.2.2))
      (b.1 - a.1).natAbs
    simp only [Nat.cast_zero, mul_zero, add_zero, Prod.eta] at h
    rw [axis_step_endpoint] at h
    have hrest : a.2 = b.2 := Prod.ext hy hz
    simpa only [hrest, Prod.eta] using h
  next hx =>
    split
    next hy =>
      have hx0 : a.1 = b.1 := by omega
      have hz : a.2.2 = b.2.2 := by unfold CornerAligned at ha; omega
      have h := axis_indexed_last
        (fun i => (a.1, a.2.1 + (if 0 < b.2.1 - a.2.1 then 1 else -1) * (i : ℤ), a.2.2))
        (b.2.1 - a.2.1).natAbs
      simp only [Nat.cast_zero, mul_zero, add_zero, Prod.eta] at h
      rw [axis_step_endpoint] at h
      simpa only [hx0, hz, Prod.eta] using h
    next hy =>
      have hx0 : a.1 = b.1 := by omega
      have hy0 : a.2.1 = b.2.1 := by omega
      have h := axis_indexed_last
        (fun i => (a.1, a.2.1, a.2.2 + (if 0 < b.2.2 - a.2.2 then 1 else -1) * (i : ℤ)))
        (b.2.2 - a.2.2).natAbs
      simp only [Nat.cast_zero, mul_zero, add_zero, Prod.eta] at h
      rw [axis_step_endpoint] at h
      simpa only [hx0, hy0, Prod.eta] using h

/-- **Every corner of an aligned corner list is a cell of its polyline.** -/
theorem corner_mem_polyline : ∀ xs : List Pt, CornersAligned xs →
    ∀ c ∈ xs, c ∈ polyline xs
  | [], _, c, hc => by simp at hc
  | [a], _, c, hc => by
    change c ∈ [a]
    exact hc
  | a :: b :: rest, h, c, hc => by
    obtain ⟨hab, hr⟩ := h
    have hb : b ∈ a :: axisSegment a b := List.mem_of_getLast? (axisSegment_last a b hab)
    have hpl : polyline (b :: rest) = b :: (polyline (b :: rest)).drop 1 := by
      cases rest <;> rfl
    rw [Segments.polyline_cons_cons]
    rcases List.mem_cons.mp hc with rfl | hc
    · exact List.mem_append_left _ List.mem_cons_self
    · have ih := corner_mem_polyline (b :: rest) hr c hc
      rw [hpl] at ih
      rcases List.mem_cons.mp ih with rfl | ih
      · exact List.mem_append_left _ hb
      · exact List.mem_append_right _ ih

end Tile.Geometry.SegmentCorners



end

-- source: Tile.Checker.FiniteSingletonTraceCertificate
section

set_option autoImplicit false

namespace Tile.Checker.FiniteSingletonTrace

open Tile.ATAM

open Tile.Checker.FiniteSeed

variable {d : ℕ} {Label : Type*} [DecidableEq Label]

namespace PortIndex

variable (index : PortIndex d Label)

end PortIndex

namespace ExactSupport

variable {S : System d Label} {st : S.State}

variable {occupied : Finset (Geometry.Position d)}

end ExactSupport

namespace KernelSnapshot

@[simp] theorem replay_nil (snapshot : KernelSnapshot d Label) :
    replay snapshot [] = snapshot := rfl

@[simp] theorem replay_cons (snapshot : KernelSnapshot d Label)
    (row : SingletonRow d Label) (rest : List (SingletonRow d Label)) :
    replay snapshot (row :: rest) = replay (advance snapshot row) rest := rfl

end KernelSnapshot

@[simp]
theorem mem_directions (direction : Geometry.Direction d) :
    direction ∈ directions d := by
  rcases direction with ⟨axis, sign⟩
  cases sign <;> simp [directions]

namespace Move

end Move

namespace CertifiedTrace

variable {S : System d Label} {start : S.State}

variable {snapshot : KernelSnapshot d Label}

variable {rows : List (SingletonRow d Label)}

end CertifiedTrace

end Tile.Checker.FiniteSingletonTrace



end

-- source: Tile.Checker.FiniteSingletonRouteTranslation
section

set_option autoImplicit false

namespace Tile.Checker.FiniteSingletonTrace

open Tile.ATAM Tile.Geometry

variable {d : ℕ} {Label : Type*} [DecidableEq Label]

/-- Translation preserves the local cut certificate, including occupancy tests. -/
theorem LocalStepOK.translate
    {S : System d Label} {index : PortIndex d Label}
    {occupied : Finset (Position d)} {row : SingletonRow d Label}
    (h : LocalStepOK S index occupied row) (v : Position d) :
    LocalStepOK S index (occupied.image (Position.translate v))
      ⟨translateMove v row.current, row.out, translateMove v row.next⟩ := by
  refine ⟨?_, ?_, h.2.2.1, ?_⟩
  · simpa [translateMove, route_nbr_translate] using congrArg (Position.translate v) h.1
  · simpa [translateMove, Finset.mem_image, (Position.translate_injective v).eq_iff] using h.2.1
  · intro out hout
    rcases h.2.2.2 out hout with hocc | hempty
    · left
      simpa only [translateMove, route_nbr_translate] using
        Finset.mem_image_of_mem (Position.translate v) hocc
    · exact Or.inr hempty

/-- The same finite template proves every translated station, independent of
its suffix length and of any unrelated occupied cells. -/
theorem RouteOK.translate
    {S : System d Label} {index : PortIndex d Label}
    (route : List (PhysicalMove (d := d) (Label := Label)))
    (occupied : Finset (Position d))
    (h : RouteOK S index occupied route) (v : Position d) :
    RouteOK S index (occupied.image (Position.translate v))
      (route.map (translateMove v)) := by
  induction route generalizing occupied with
  | nil => trivial
  | cons current rest ih =>
      cases rest with
      | nil => trivial
      | cons next rest =>
          obtain ⟨⟨out, hlocal⟩, hrest⟩ := h
          refine ⟨⟨out, hlocal.translate v⟩, ?_⟩
          simpa [Finset.image_insert, translateMove] using
            ih (insert current.1 occupied) hrest

end Tile.Checker.FiniteSingletonTrace



end

-- source: Tile.Checker.TreeStock
section

set_option autoImplicit false

namespace Tile.Checker.TreeStock

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.IndexTree

theorem blankRow_code (q : Direction 3) : blankRow.code q = 0 := by
  unfold TileRow.code blankRow
  split_ifs <;> rfl

variable (N : ℕ)

variable {N}

namespace Stock

variable (s : Stock)

/-- Buckets beyond the tree are empty. -/
theorem bucketAt_of_ge (d : Direction 3) (hwf : (s.bucket d).wfB = true) (c : Nat)
    (hc : (s.bucket d).size ≤ c) : s.bucketAt d c = [] := by
  unfold bucketAt
  rw [T.get?_eq _ hwf, List.getElem?_eq_none]
  · rfl
  · rw [← T.size_eq_length _ hwf]; exact hc

/-- Case analysis over the six directions of the cubic grid. -/
theorem dir_cases (P : Direction 3 → Prop) (h1 : P xm) (h2 : P xp) (h3 : P ym) (h4 : P yp)
    (h5 : P zm) (h6 : P zp) : ∀ d, P d := by
  rintro ⟨a, sg⟩
  fin_cases a <;> cases sg <;>
    first | exact h1 | exact h2 | exact h3 | exact h4 | exact h5 | exact h6

variable {s}

variable (s)

variable {s}

/-- **A receiver query is a tree lookup.** -/
theorem indexedIncoming_tileAt (S : System 3 (Fin N)) (hphysics : S.glue = physics N)
    (h : s.OK (N := N)) (i : Nat) (out : Direction 3) :
    indexedIncoming S s.portIndex (s.tileAt i) out =
      ((s.receiversIdx (s.rowAt i) out).map (s.tileAt (N := N))).toFinset := by
  have htile : s.tileAt i out = decodePort N ((s.rowAt i).code out) := rfl
  unfold indexedIncoming receiversIdx
  rw [htile]
  generalize (s.rowAt i).code out = c
  cases c with
  | zero => simp [decodePort]
  | succ k =>
      by_cases hk : k < N
      · simp only [decodePort, hk, dif_pos, hphysics, physics, zero_lt_one, if_true,
          PortIndex.lookup, portIndex, Finset.mem_univ, portFiber]
      · -- an out-of-range code decodes to a blank face, and its bucket is empty
        have hnil : s.bucketAt out.opposite k = [] :=
          s.bucketAt_of_ge _ (h.bucket_wf _) k (le_trans (h.bucket_size _) (Nat.le_of_not_lt hk))
        simp [decodePort, hk, hnil]

variable (s)

variable {s}

/-- **Soundness of the numeric route check.** -/
theorem rawRouteCheck_sound (S : System 3 (Fin N)) (hphysics : S.glue = physics N)
    (h : s.OK (N := N)) (route : List (Position 3 × Nat)) (occupied : List (Position 3))
    (hcheck : s.rawRouteCheck occupied route = true) :
    RouteOK S s.portIndex occupied.toFinset (route.map (s.decode (N := N))) := by
  induction route generalizing occupied with
  | nil => trivial
  | cons current rest ih =>
      cases rest with
      | nil => trivial
      | cons next rest =>
          simp only [rawRouteCheck, Bool.and_eq_true, decide_eq_true_eq] at hcheck
          simp only [List.map_cons]
          obtain ⟨⟨⟨⟨hnbr, hfree⟩, hrecv⟩, hall⟩, hrest⟩ := hcheck
          refine ⟨⟨routeDirection current.1 next.1, ?_, ?_, ?_, ?_⟩, ?_⟩
          · exact hnbr
          · simpa [decode] using hfree
          · change indexedIncoming S s.portIndex (s.tileAt current.2) _ = {s.tileAt next.2}
            rw [indexedIncoming_tileAt S hphysics h, hrecv]
            simp
          · intro d hd
            have hh := List.all_eq_true.mp hall d (mem_directions d)
            simp only [Bool.or_eq_true, decide_eq_true_eq] at hh
            rcases hh with (hh | hh) | hh
            · exact False.elim (hd hh)
            · left; simpa [decode] using hh
            · right
              change indexedIncoming S s.portIndex (s.tileAt current.2) d = ∅
              rw [indexedIncoming_tileAt S hphysics h, hh]
              simp
          · have := ih (current.1 :: occupied) hrest
            simpa [decode, List.toFinset_cons] using this

end Stock

end Tile.Checker.TreeStock



end

-- source: Tile.Checker.GenStock
section

set_option autoImplicit false

namespace Tile.Checker.IndexTree

variable {α : Type}

theorem T.ofFnAux_size (f : Nat → α) :
    ∀ (fuel lo n : Nat), n ≤ fuel → (T.ofFnAux f fuel lo n).size = n
  | 0, lo, n, h => by
      have : n = 0 := by omega
      subst this; rfl
  | fuel + 1, lo, n, _ => by
      by_cases h0 : n = 0
      · subst h0; rfl
      · simp only [T.ofFnAux, h0, if_false, T.size]

theorem T.ofFnAux_wf (f : Nat → α) :
    ∀ (fuel lo n : Nat), n ≤ fuel → (T.ofFnAux f fuel lo n).wfB = true
  | 0, lo, n, h => by
      have : n = 0 := by omega
      subst this; rfl
  | fuel + 1, lo, n, h => by
      by_cases h0 : n = 0
      · subst h0; rfl
      · have h1 : n / 2 ≤ fuel := by omega
        have h2 : n - n / 2 - 1 ≤ fuel := by omega
        simp only [T.ofFnAux, h0, if_false, T.wfB, Bool.and_eq_true, beq_iff_eq,
          T.ofFnAux_size f fuel _ _ h1, T.ofFnAux_size f fuel _ _ h2,
          T.ofFnAux_wf f fuel _ _ h1, T.ofFnAux_wf f fuel _ _ h2, and_true]
        omega

/-- **Lookup in a generated tree is the rule.** -/
theorem T.ofFnAux_get? (f : Nat → α) :
    ∀ (fuel lo n : Nat), n ≤ fuel → ∀ i,
      (T.ofFnAux f fuel lo n).get? i = if i < n then some (f (lo + i)) else none
  | 0, lo, n, h, i => by
      have : n = 0 := by omega
      subst this; simp [T.ofFnAux, T.get?]
  | fuel + 1, lo, n, h, i => by
      by_cases h0 : n = 0
      · subst h0; simp [T.ofFnAux, T.get?]
      · have h1 : n / 2 ≤ fuel := by omega
        have h2 : n - n / 2 - 1 ≤ fuel := by omega
        simp only [T.ofFnAux, h0, if_false, T.get?, T.ofFnAux_size f fuel _ _ h1]
        by_cases hl : i < n / 2
        · rw [if_pos hl, T.ofFnAux_get? f fuel lo _ h1 i, if_pos hl, if_pos (by omega)]
        · rw [if_neg hl]
          by_cases he : i = n / 2
          · rw [if_pos he, if_pos (by omega), he]
          · rw [if_neg he, T.ofFnAux_get? f fuel _ _ h2]
            by_cases hr : i - n / 2 - 1 < n - n / 2 - 1
            · rw [if_pos hr, if_pos (by omega)]
              congr 2
              omega
            · rw [if_neg hr, if_neg (by omega)]

@[simp] theorem T.ofFn_size (f : Nat → α) (n : Nat) : (T.ofFn f n).size = n :=
  T.ofFnAux_size f n 0 n le_rfl

theorem T.ofFn_wf (f : Nat → α) (n : Nat) : (T.ofFn f n).wfB = true :=
  T.ofFnAux_wf f n 0 n le_rfl

theorem T.ofFn_get? (f : Nat → α) (n i : Nat) :
    (T.ofFn f n).get? i = if i < n then some (f i) else none := by
  rw [T.ofFn, T.ofFnAux_get? f n 0 n le_rfl, Nat.zero_add]

end Tile.Checker.IndexTree

namespace Tile.Checker.TreeStock

open Tile.Geometry Tile.Checker.IndexTree

theorem TileRow.ofCodes_code (f : Direction 3 → Nat) (q : Direction 3) :
    (TileRow.ofCodes f).code q = f q := by
  revert q
  apply Stock.dir_cases (fun q => (TileRow.ofCodes f).code q = f q) <;>
    simp [TileRow.ofCodes, TileRow.code, xm, xp, ym, yp, zm, zp]

namespace Stock

variable {N : Nat} (s : Stock)

end Stock

namespace GenStock

variable {N : Nat} (g : GenStock N)

theorem count_eq : g.toStock.count = g.nR := T.ofFn_size _ _

theorem rowAt_eq (i : Nat) (hi : i < g.nR) : g.toStock.rowAt i = g.rowOf i := by
  simp [toStock, Stock.rowAt, T.ofFn_get?, hi]

theorem bucketAt_eq (d : Direction 3) (c : Nat) :
    g.toStock.bucketAt d c = if c < N then g.bucketOf d c else [] := by
  unfold Stock.bucketAt toStock
  dsimp only
  rw [T.ofFn_get?]
  split <;> rfl

theorem codeOf_eq_succ {p : Option g.Lab} {c : Nat} (h : g.codeOf p = c + 1) :
    ∃ l, p = some l ∧ g.encL l = c := by
  cases p with
  | none => exact Nat.noConfusion h
  | some l => exact ⟨l, rfl, Nat.succ.inj h⟩

/-- **The rendered stock is consistent**, at a variable rule. -/
theorem ok : g.toStock.OK (N := N) where
  rows_wf := T.ofFn_wf _ _
  bucket_wf := fun _ => T.ofFn_wf _ _
  bucket_size := fun _ => by simp [toStock]
  sound := by
    intro d c i hi
    rw [bucketAt_eq] at hi
    split at hi
    · unfold bucketOf at hi
      split at hi
      · simp at hi
      · rename_i l hl
        obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hi
        have hlt := g.encR_lt r
        refine ⟨by rw [count_eq]; exact hlt, ?_⟩
        rw [rowAt_eq g _ hlt]
        unfold rowOf
        rw [g.decR_encR r]
        dsimp only
        rw [TileRow.ofCodes_code, (g.owners_spec l d r).mp hr]
        show g.encL l + 1 = c + 1
        rw [g.encL_of_decL c l hl]
    · simp at hi
  complete := by
    intro d i hi c hc
    rw [count_eq] at hi
    rw [rowAt_eq g i hi] at hc
    unfold rowOf at hc
    split at hc
    · rw [blankRow_code] at hc; exact Nat.noConfusion hc
    · rename_i r hr
      rw [TileRow.ofCodes_code] at hc
      obtain ⟨l, hl, rfl⟩ := g.codeOf_eq_succ hc
      rw [bucketAt_eq, if_pos (g.encL_lt l)]
      unfold bucketOf
      rw [g.decL_encL l]
      dsimp only
      exact List.mem_map.mpr ⟨r, (g.owners_spec l d r).mpr hl, g.encR_of_decR i r hr⟩

end GenStock

namespace TemplateStock

variable {N : Nat} (t : TemplateStock N)

attribute [instance] TemplateStock.decLab

end TemplateStock

end Tile.Checker.TreeStock



end

-- source: Tile.Construction.Prefix.Stock
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.Stock

open Tile.Geometry Tile.Checker Tile.Checker.IndexTree Tile.Checker.TreeStock

open Tile.Construction.Prefix.StockTail

section Q6

open Tile.Construction.Prefix.StockStation Tile.Construction.Prefix.StockStates

open Tile.Construction.Prefix.Transition

end Q6

section Probe

open Tile.Construction.Prefix.StockProbe

end Probe

/-- `Stock.OK`, proved at a variable rule (`GenStock.ok`). -/
theorem stock_ok : stock.OK (N := N) := gen.ok

end Tile.Construction.Prefix.Stock



end

-- source: Tile.Construction.Prefix.ReaderCheckBase
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.Q6serGen

open Tile.Checker.IndexTree Tile.Checker.TreeStock

/-- The stock is the rule-generated stock. -/
theorem stock_eq_gen : stock = Tile.Construction.Prefix.Stock.stock := rfl

/-- **The stock certificate, by rule** (`GenStock.ok` at a variable rule; no table is evaluated). -/
theorem stock_ok_gen : stock.OK (N := labelCount) := stock_eq_gen ▸ Tile.Construction.Prefix.Stock.stock_ok

theorem stock_rows_wf : stock.rows.wfB = true := stock_ok_gen.rows_wf

end Tile.Construction.Prefix.Q6serGen



end

-- source: Tile.Construction.Prefix.ReaderCheckDirYp
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.Q6serGen

open Tile.Checker.IndexTree Tile.Checker.TreeStock

theorem stock_bucket_wf_Yp : (stock.bucket yp).wfB = true := stock_ok_gen.bucket_wf yp

theorem stock_bucket_size_Yp : (stock.bucket yp).size ≤ labelCount := stock_ok_gen.bucket_size yp

theorem stock_sound_Yp :
    ∀ c i, i ∈ stock.bucketAt yp c → i < stock.count ∧ (stock.rowAt i).code yp = c + 1 :=
  stock_ok_gen.sound yp

theorem stock_complete_Yp :
    ∀ i, i < stock.count → ∀ c, (stock.rowAt i).code yp = c + 1 → i ∈ stock.bucketAt yp c :=
  stock_ok_gen.complete yp

end Tile.Construction.Prefix.Q6serGen



end

-- source: Tile.Construction.Prefix.ReaderCheckDirYm
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.Q6serGen

open Tile.Checker.IndexTree Tile.Checker.TreeStock

theorem stock_bucket_wf_Ym : (stock.bucket ym).wfB = true := stock_ok_gen.bucket_wf ym

theorem stock_bucket_size_Ym : (stock.bucket ym).size ≤ labelCount := stock_ok_gen.bucket_size ym

theorem stock_sound_Ym :
    ∀ c i, i ∈ stock.bucketAt ym c → i < stock.count ∧ (stock.rowAt i).code ym = c + 1 :=
  stock_ok_gen.sound ym

theorem stock_complete_Ym :
    ∀ i, i < stock.count → ∀ c, (stock.rowAt i).code ym = c + 1 → i ∈ stock.bucketAt ym c :=
  stock_ok_gen.complete ym

end Tile.Construction.Prefix.Q6serGen



end

-- source: Tile.Construction.Prefix.ReaderCheckDirZp
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.Q6serGen

open Tile.Checker.IndexTree Tile.Checker.TreeStock

theorem stock_bucket_wf_Zp : (stock.bucket zp).wfB = true := stock_ok_gen.bucket_wf zp

theorem stock_bucket_size_Zp : (stock.bucket zp).size ≤ labelCount := stock_ok_gen.bucket_size zp

theorem stock_sound_Zp :
    ∀ c i, i ∈ stock.bucketAt zp c → i < stock.count ∧ (stock.rowAt i).code zp = c + 1 :=
  stock_ok_gen.sound zp

theorem stock_complete_Zp :
    ∀ i, i < stock.count → ∀ c, (stock.rowAt i).code zp = c + 1 → i ∈ stock.bucketAt zp c :=
  stock_ok_gen.complete zp

end Tile.Construction.Prefix.Q6serGen



end

-- source: Tile.Construction.Prefix.ReaderCheckDirXp
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.Q6serGen

open Tile.Checker.IndexTree Tile.Checker.TreeStock

theorem stock_bucket_wf_Xp : (stock.bucket xp).wfB = true := stock_ok_gen.bucket_wf xp

theorem stock_bucket_size_Xp : (stock.bucket xp).size ≤ labelCount := stock_ok_gen.bucket_size xp

theorem stock_sound_Xp :
    ∀ c i, i ∈ stock.bucketAt xp c → i < stock.count ∧ (stock.rowAt i).code xp = c + 1 :=
  stock_ok_gen.sound xp

theorem stock_complete_Xp :
    ∀ i, i < stock.count → ∀ c, (stock.rowAt i).code xp = c + 1 → i ∈ stock.bucketAt xp c :=
  stock_ok_gen.complete xp

end Tile.Construction.Prefix.Q6serGen



end

-- source: Tile.Construction.Prefix.ReaderCheckDirXm
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.Q6serGen

open Tile.Checker.IndexTree Tile.Checker.TreeStock

theorem stock_bucket_wf_Xm : (stock.bucket xm).wfB = true := stock_ok_gen.bucket_wf xm

theorem stock_bucket_size_Xm : (stock.bucket xm).size ≤ labelCount := stock_ok_gen.bucket_size xm

theorem stock_sound_Xm :
    ∀ c i, i ∈ stock.bucketAt xm c → i < stock.count ∧ (stock.rowAt i).code xm = c + 1 :=
  stock_ok_gen.sound xm

theorem stock_complete_Xm :
    ∀ i, i < stock.count → ∀ c, (stock.rowAt i).code xm = c + 1 → i ∈ stock.bucketAt xm c :=
  stock_ok_gen.complete xm

end Tile.Construction.Prefix.Q6serGen



end

-- source: Tile.Construction.Prefix.ReaderCheckDirZm
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.Q6serGen

open Tile.Checker.IndexTree Tile.Checker.TreeStock

theorem stock_bucket_wf_Zm : (stock.bucket zm).wfB = true := stock_ok_gen.bucket_wf zm

theorem stock_bucket_size_Zm : (stock.bucket zm).size ≤ labelCount := stock_ok_gen.bucket_size zm

theorem stock_sound_Zm :
    ∀ c i, i ∈ stock.bucketAt zm c → i < stock.count ∧ (stock.rowAt i).code zm = c + 1 :=
  stock_ok_gen.sound zm

theorem stock_complete_Zm :
    ∀ i, i < stock.count → ∀ c, (stock.rowAt i).code zm = c + 1 → i ∈ stock.bucketAt zm c :=
  stock_ok_gen.complete zm

end Tile.Construction.Prefix.Q6serGen



end

-- source: Tile.Construction.Prefix.ReaderStockOK
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.Q6serGen

open Tile.Geometry Tile.Checker.TreeStock Tile.Checker.FiniteSingletonTrace

/-- **The stock certificate**: tree sizes exact, and in each of the six
directions every bucket entry carries its label and every labelled face is in
its bucket. -/
theorem stock_ok : stock.OK (N := labelCount) where
  rows_wf := stock_rows_wf
  bucket_wf := Tile.Checker.TreeStock.Stock.dir_cases _ stock_bucket_wf_Xm stock_bucket_wf_Xp stock_bucket_wf_Ym stock_bucket_wf_Yp stock_bucket_wf_Zm stock_bucket_wf_Zp
  bucket_size := Tile.Checker.TreeStock.Stock.dir_cases _ stock_bucket_size_Xm stock_bucket_size_Xp stock_bucket_size_Ym stock_bucket_size_Yp stock_bucket_size_Zm stock_bucket_size_Zp
  sound := Tile.Checker.TreeStock.Stock.dir_cases _ stock_sound_Xm stock_sound_Xp stock_sound_Ym stock_sound_Yp stock_sound_Zm stock_sound_Zp
  complete := Tile.Checker.TreeStock.Stock.dir_cases _ stock_complete_Xm stock_complete_Xp stock_complete_Ym stock_complete_Yp stock_complete_Zm stock_complete_Zp

end Tile.Construction.Prefix.Q6serGen



end

-- source: Tile.Construction.Chain.Data
section

set_option autoImplicit false

namespace Tile.Construction.Chain.Chain

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.Q6serGen

theorem tmpl_cons (k : CKind) : chainTmpl k = headE k :: (chainTmpl k).tail := by
  cases k <;> rfl

theorem tmpl_X : chainTmpl .X = [headE .X] := rfl

theorem dOf_PF : dOf .P .F = -1 := rfl

theorem dOf_FM : dOf .F .M = -1 := rfl

theorem dOf_MM : dOf .M .M = -1 := rfl

theorem dOf_MHE : dOf .M .HE = 1 := rfl

theorem dOf_HEQ : dOf .HE .Q = 1 := rfl

theorem dOf_QQ : dOf .Q .Q = 1 := rfl

theorem dOf_QTC : dOf .Q .TC = -1 := rfl

theorem dOf_TCW : dOf .TC .W = -1 := rfl

theorem dOf_WW : dOf .W .W = -1 := rfl

theorem dOf_WHS : dOf .W .HS = 0 := rfl

theorem dOf_HSX : dOf .HS .X = 0 := rfl

theorem chk_PF : stepChk .P .F = true := by decide +kernel

theorem chk_FM : stepChk .F .M = true := by decide +kernel

theorem chk_MM : stepChk .M .M = true := by decide +kernel

theorem chk_MHE : stepChk .M .HE = true := by decide +kernel

theorem chk_HEQ : stepChk .HE .Q = true := by decide +kernel

theorem chk_QQ : stepChk .Q .Q = true := by decide +kernel

theorem chk_QTC : stepChk .Q .TC = true := by decide +kernel

theorem chk_TCW : stepChk .TC .W = true := by decide +kernel

theorem chk_WW : stepChk .W .W = true := by decide +kernel

theorem chk_WHS : stepChk .W .HS = true := by decide +kernel

theorem chk_HSX : stepChk .HS .X = true := by decide +kernel

open Tile.Geometry.Segments (polyline pieceBoxes Covers covers_polyline covers_single InReg region_of_covers ClipApart apart_of_clip nodup_polyline)

/-- **The cells of every template are the polyline through its turning points.** -/
theorem cellsK_poly (k : CKind) : cellsK k = polyline (chainTurns k) := by
  cases k <;> decide +kernel

theorem cellsK_covers (k : CKind) : Covers (cellsK k) (pieceBoxes (chainTurns k)) := by
  rw [cellsK_poly]
  exact covers_polyline _

/-- Every template cell has `x ∈ [-35, 33]`, read off the corners. -/
theorem cellsK_x (k : CKind) : ∀ c ∈ cellsK k, -35 ≤ c.1 ∧ c.1 ≤ 33 := by
  intro c hc
  have h := region_of_covers (cellsK_covers k) (x0 := -35) (x1 := 33) (y0 := -1000)
    (y1 := 1000) (z0 := -1000) (z1 := 1000) (by cases k <;> decide +kernel) c hc
  unfold InReg at h
  omega

/-- Consecutive turning points of every template differ in at most one coordinate. -/
theorem chainTurns_cornersAligned (k : CKind) :
    Tile.Geometry.SegmentCorners.CornersAligned (chainTurns k) := by
  cases k <;> simp [chainTurns, Tile.Geometry.SegmentCorners.CornersAligned,
    Tile.Geometry.SegmentCorners.CornerAligned]

/-- **A turning point of a template is a template cell.** -/
theorem cellsK_of_turn {k : CKind} {c : Cell} (h : c ∈ chainTurns k) : c ∈ cellsK k := by
  rw [cellsK_poly]
  exact Tile.Geometry.SegmentCorners.corner_mem_polyline _ (chainTurns_cornersAligned k) c h

theorem mem_fork : (-1, 8, 5) ∈ cellsK .P ∧ (-1, 8, 5) ∈ cellsK .F ∧ (-1, 8, 5) ∈ cellsK .M :=
  ⟨cellsK_of_turn (by simp [chainTurns]), cellsK_of_turn (by simp [chainTurns]),
    cellsK_of_turn (by simp [chainTurns])⟩

theorem mem_M_reader : (31, 19, -1) ∈ cellsK .M :=
  cellsK_of_turn (by simp [chainTurns])

theorem mem_Q_prev : (0, 19, -1) ∈ cellsK .HE ∧ (0, 19, -1) ∈ cellsK .Q :=
  ⟨cellsK_of_turn (by simp [chainTurns]), cellsK_of_turn (by simp [chainTurns])⟩

theorem mem_F_stop : (32, 18, -1) ∈ cellsK .F :=
  cellsK_of_turn (by simp [chainTurns])

theorem mem_seal : (-2, 18, -16) ∈ cellsK .TC ∧ (-2, 18, -16) ∈ cellsK .W :=
  ⟨cellsK_of_turn (by simp [chainTurns]), cellsK_of_turn (by simp [chainTurns])⟩

/-- **`sepX` from segment boxes**: if the boxes of `L1` are apart from the boxes of `L2` moved by
`32 d` for every bad near offset `d`, no cell of `L1` meets a cell of `L2` at a bad offset. -/
theorem sepX_of_clip {bad : ℤ → Bool} {L1 L2 : List Cell} {S T : List (Cell × Cell)}
    (h1 : Covers L1 S) (h2 : Covers L2 T)
    (hx1 : ∀ p ∈ L1, -35 ≤ p.1 ∧ p.1 ≤ 33) (hx2 : ∀ q ∈ L2, -35 ≤ q.1 ∧ q.1 ≤ 33)
    (hd : ∀ d ∈ nearD, bad d = true → ClipApart S T (32 * d) 0 0) :
    sepX bad L1 L2 = true := by
  unfold sepX
  refine List.all_eq_true.mpr fun p hp => List.all_eq_true.mpr fun q hq => ?_
  show (!(decide (p.2.1 = q.2.1) && decide (p.2.2 = q.2.2) && decide ((p.1 - q.1) % 32 = 0) &&
    bad ((p.1 - q.1) / 32))) = true
  cases h : (decide (p.2.1 = q.2.1) && decide (p.2.2 = q.2.2) &&
      decide ((p.1 - q.1) % 32 = 0) && bad ((p.1 - q.1) / 32))
  · rfl
  · exfalso
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨hy, hz⟩, hm⟩, hb⟩ := h
    obtain ⟨hp1, hp2⟩ := hx1 p hp
    obtain ⟨hq1, hq2⟩ := hx2 q hq
    have hpd : p.1 = q.1 + 32 * ((p.1 - q.1) / 32) := by omega
    have hdm : (p.1 - q.1) / 32 ∈ nearD := by
      have hlo : -2 ≤ (p.1 - q.1) / 32 := by omega
      have hhi : (p.1 - q.1) / 32 ≤ 2 := by omega
      have : (p.1 - q.1) / 32 = -2 ∨ (p.1 - q.1) / 32 = -1 ∨ (p.1 - q.1) / 32 = 0 ∨
          (p.1 - q.1) / 32 = 1 ∨ (p.1 - q.1) / 32 = 2 := by omega
      rcases this with e | e | e | e | e <;> rw [e] <;> decide
    exact apart_of_clip h1 h2 (hd _ hdm hb) p hp q hq ⟨hpd, by omega, by omega⟩

theorem chk_nodup (k : CKind) : (cellsK k).Nodup := by
  rw [cellsK_poly]
  cases k
  all_goals exact nodup_polyline (by decide +kernel) (by decide +kernel)

theorem chk_sep (k k' : CKind) : sepX (badT k k') (cellsK k) (cellsK k') = true :=
  sepX_of_clip (cellsK_covers k) (cellsK_covers k') (cellsK_x k) (cellsK_x k')
    (by cases k <;> cases k' <;> decide +kernel)

theorem chk_bsep (b : BKind) (k : CKind) :
    sepX (fun d => !(bclashB b k d)) [bCell b] (cellsK k) = true :=
  sepX_of_clip (covers_single (bCell b)) (cellsK_covers k)
    (by cases b <;> decide +kernel) (cellsK_x k)
    (by cases b <;> cases k <;> decide +kernel)

end Tile.Construction.Chain.Chain



end

-- source: Tile.Construction.Chain.Chain
section

set_option autoImplicit false

namespace Tile.Construction.Chain.Chain

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.Q6serGen

open Tile.Construction.Prefix.PrefixReader (tileOf headTile)

open Tile.Construction.Probe.Probe (probeDriver luTile)

@[simp] theorem cellPos_zero (c : Cell) : cellPos c 0 = c.1 := by simp [cellPos, pos]

@[simp] theorem cellPos_one (c : Cell) : cellPos c 1 = c.2.1 := by simp [cellPos, pos]

@[simp] theorem cellPos_two (c : Cell) : cellPos c 2 = c.2.2 := by simp [cellPos, pos]

theorem cellPos_injective : Function.Injective cellPos := by
  intro a b h
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  have h2 := congrFun h 2
  simp only [cellPos_zero, cellPos_one, cellPos_two] at h0 h1 h2
  exact Prod.ext h0 (Prod.ext h1 h2)

theorem addCell_injective (v : Cell) : Function.Injective (addCell v) := by
  intro a b h
  simp only [addCell, Prod.mk.injEq] at h
  obtain ⟨h1, h2, h3⟩ := h
  exact Prod.ext (by omega) (Prod.ext (by omega) (by omega))

theorem cp_injective (c : ℤ) : Function.Injective (cp c) :=
  fun _ _ h => addCell_injective _ (cellPos_injective h)

theorem cellPos_addCell (v c : Cell) :
    cellPos (addCell v c) = Position.translate (cellPos v) (cellPos c) := by
  funext i
  fin_cases i <;> simp [addCell, cellPos, pos, Position.translate_apply]

theorem dec_atE (v : Cell) (e : Entry) :
    dec (atE v e) = translateMove (cellPos v) (dec e) := by
  show (cellPos (addCell v e.cell), _) = (Position.translate (cellPos v) (cellPos e.cell), _)
  rw [cellPos_addCell]
  rfl

theorem atE_atE (u v : Cell) (e : Entry) : atE u (atE v e) = atE (addCell u v) e := by
  simp only [atE, addCell, add_assoc]

theorem addCell_col (a d : ℤ) : addCell (col a) (col d) = col (a + d) := by
  simp only [addCell, col, add_zero, mul_add]

/-- Moving a template cell between columns. -/
theorem cp_shift (c d x y z x' : ℤ) (h : 32 * c + x = 32 * d + x') :
    cp c (x, y, z) = cp d (x', y, z) := by
  show cellPos (32 * c + x, 0 + y, 0 + z) = cellPos (32 * d + x', 0 + y, 0 + z)
  rw [h]

/-- **Weakening of a route certificate.** -/
theorem routeOK_mono (S : System 3 Label) :
    ∀ (r : List (PhysicalMove 3 Label)) (occ occ' : Finset (Position 3)),
      RouteOK S idx occ r → occ ⊆ occ' → (∀ x ∈ r.tail, x.1 ∈ occ' → x.1 ∈ occ) →
      RouteOK S idx occ' r
  | [], _, _, _, _, _ => trivial
  | [_], _, _, _, _, _ => trivial
  | cur :: nxt :: rest, occ, occ', h, hsub, hfresh => by
      obtain ⟨⟨out, h1, h2, h3, h4⟩, hr⟩ := h
      refine ⟨⟨out, h1, fun hm => h2 (hfresh nxt (by simp) hm), h3,
        fun d hd => (h4 d hd).imp_left (fun h => hsub h)⟩,
        routeOK_mono S (nxt :: rest) (insert cur.1 occ) (insert cur.1 occ') hr
          (Finset.insert_subset_insert _ hsub) ?_⟩
      intro x hx hmem
      rw [Finset.mem_insert] at hmem ⊢
      rcases hmem with h | h
      · exact Or.inl h
      · exact Or.inr (hfresh x (List.mem_cons_of_mem _ hx) h)

/-- **Gluing two route certificates** at the handoff move `h`. -/
theorem routeOK_append (S : System 3 Label) :
    ∀ (p : List (PhysicalMove 3 Label)) (h : PhysicalMove 3 Label)
      (rest : List (PhysicalMove 3 Label)) (occ : Finset (Position 3)),
      RouteOK S idx occ (p ++ [h]) → RouteOK S idx (occ ∪ cellsOf p) (h :: rest) →
      RouteOK S idx occ (p ++ h :: rest)
  | [], h, rest, occ, _, h2 => by
      have e : occ ∪ cellsOf [] = occ := by simp [cellsOf]
      rw [e] at h2
      exact h2
  | [a], h, rest, occ, h1, h2 => by
      have h1' : RouteOK S idx occ [a, h] := h1
      obtain ⟨hs, -⟩ := h1'
      show RouteOK S idx occ (a :: h :: rest)
      refine ⟨hs, ?_⟩
      have e : occ ∪ cellsOf [a] = insert a.1 occ := by
        ext x
        simp only [cellsOf, Finset.mem_union, Finset.mem_insert, List.mem_toFinset, List.map_cons,
          List.map_nil, List.mem_cons, List.not_mem_nil, or_false]
        tauto
      rw [e] at h2
      exact h2
  | a :: b :: p, h, rest, occ, h1, h2 => by
      have h1' : RouteOK S idx occ (a :: b :: (p ++ [h])) := h1
      obtain ⟨hs, hr⟩ := h1'
      show RouteOK S idx occ (a :: b :: (p ++ h :: rest))
      refine ⟨hs, ?_⟩
      have e : insert a.1 occ ∪ cellsOf (b :: p) = occ ∪ cellsOf (a :: b :: p) := by
        ext x
        simp only [cellsOf, Finset.mem_union, Finset.mem_insert, List.mem_toFinset, List.map_cons,
          List.mem_cons]
        tauto
      exact routeOK_append S (b :: p) h rest (insert a.1 occ) hr (by rw [e]; exact h2)

theorem Fresh.next {occ : Finset (Position 3)} {p : List (PhysicalMove 3 Label)}
    {h : PhysicalMove 3 Label} {rest : List (PhysicalMove 3 Label)}
    (hF : Fresh occ (p ++ h :: rest)) : Fresh (occ ∪ cellsOf p) (h :: rest) := by
  obtain ⟨hnd, hocc⟩ := hF
  rw [List.map_append, List.nodup_append] at hnd
  refine ⟨hnd.2.1, fun x hx hm => ?_⟩
  rw [Finset.mem_union] at hm
  rcases hm with hm | hm
  · exact hocc x (List.mem_append_right _ hx) hm
  · rw [cellsOf, List.mem_toFinset] at hm
    exact hnd.2.2 _ hm _ (List.mem_map_of_mem hx) rfl

/-- One step: a locally checked piece `p` handing off to `h`, then a certified rest. -/
theorem route_step (S : System 3 Label) {occ loc : Finset (Position 3)}
    {p : List (PhysicalMove 3 Label)} {h : PhysicalMove 3 Label}
    {rest : List (PhysicalMove 3 Label)}
    (hF : Fresh occ (p ++ h :: rest)) (hloc : RouteOK S idx loc (p ++ [h]))
    (hsub : loc ⊆ occ) (hnext : RouteOK S idx (occ ∪ cellsOf p) (h :: rest)) :
    RouteOK S idx occ (p ++ h :: rest) := by
  refine routeOK_append S p h rest occ (routeOK_mono S _ loc occ hloc hsub ?_) hnext
  intro x hx hm
  have hx' : x ∈ p ++ h :: rest := by
    have := List.mem_of_mem_tail hx
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at this ⊢
    tauto
  exact absurd hm (hF.2 x hx')

/-- **A kernel-checked template, translated**, is a route certificate from its
translated blockers. -/
theorem local_at (S : System 3 Label) (hphysics : S.glue = physics labelCount) (v : Cell)
    (blk : List Cell) (L : List Entry)
    (h : stock.rawRouteCheck (blk.map cellPos) (L.map ent) = true) :
    RouteOK S idx ((blk.map fun c => cellPos (addCell v c)).toFinset) (mv (atL v L)) := by
  have h1 := RouteOK.translate _ _
    (Tile.Checker.TreeStock.Stock.rawRouteCheck_sound S hphysics stock_ok _ _ h) (cellPos v)
  have e1 : ((blk.map cellPos).toFinset).image (Position.translate (cellPos v)) =
      (blk.map fun c => cellPos (addCell v c)).toFinset := by
    ext p
    simp only [Finset.mem_image, List.mem_toFinset, List.mem_map]
    constructor
    · rintro ⟨_, ⟨c, hc, rfl⟩, rfl⟩
      exact ⟨c, hc, cellPos_addCell v c⟩
    · rintro ⟨c, hc, rfl⟩
      exact ⟨_, ⟨c, hc, rfl⟩, (cellPos_addCell v c).symm⟩
  have e2 : ((L.map ent).map (stock.decode (N := labelCount))).map
      (translateMove (cellPos v)) = mv (atL v L) := by
    simp only [mv, atL, List.map_map]
    apply List.map_congr_left
    intro e _
    exact (dec_atE v e).symm
  rw [e1, e2] at h1
  exact h1

theorem route_cons_head (y : CKind × ℤ) (r : List (CKind × ℤ)) :
    route (y :: r) =
      dec (atE (col y.2) (headE y.1)) :: (mv (atL (col y.2) (chainTmpl y.1).tail) ++ route r) := by
  show pm y ++ route r = _
  unfold pm
  conv_lhs => rw [tmpl_cons y.1]
  rfl

theorem mem_pm (k : CKind) (a : ℤ) {u : Cell} (hu : u ∈ cellsK k) :
    cp a u ∈ cellsOf (pm (k, a)) := by
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hu
  rw [cellsOf, List.mem_toFinset]
  exact List.mem_map.mpr ⟨dec (atE (col a) e),
    List.mem_map.mpr ⟨_, List.mem_map.mpr ⟨e, he, rfl⟩, rfl⟩, rfl⟩

theorem steps_cons2 {occ : Finset (Position 3)} {x y : CKind × ℤ} {rest : List (CKind × ℤ)} :
    Steps occ (x :: y :: rest) ↔
      (y.2 = x.2 + dOf x.1 y.1 ∧ stepChk x.1 y.1 = true ∧
        (∀ b ∈ blkOf x.1 y.1, cp x.2 b ∈ occ) ∧
        Steps (occ ∪ cellsOf (pm x)) (y :: rest)) := Iff.rfl

theorem steps_X {occ : Finset (Position 3)} {c : ℤ} : Steps occ [(.X, c)] := tmpl_X

/-- **The invariant certifies the route.** -/
theorem steps_ok (S : System 3 Label) (hphysics : S.glue = physics labelCount) :
    ∀ (pl : List (CKind × ℤ)) (occ : Finset (Position 3)),
      Fresh occ (route pl) → Steps occ pl → RouteOK S idx occ (route pl)
  | [], _, _, _ => trivial
  | [x], occ, _, h => by
      show RouteOK S idx occ (mv (atL (col x.2) (chainTmpl x.1)) ++ [])
      have h' : chainTmpl x.1 = [headE x.1] := h
      rw [h']
      trivial
  | x :: y :: rest, occ, hF, hs => by
      obtain ⟨hd, hc, hb, hs⟩ := steps_cons2.mp hs
      have hloc := local_at S hphysics (col x.2) (blkOf x.1 y.1) (chainTmpl x.1 ++ [nxRel x.1 y.1])
          hc
      have e : mv (atL (col x.2) (chainTmpl x.1 ++ [nxRel x.1 y.1])) =
          pm x ++ [dec (atE (col y.2) (headE y.1))] := by
        simp only [mv, atL, List.map_append, List.map_cons, List.map_nil, pm, nxRel, atE_atE,
          addCell_col, ← hd]
      rw [e] at hloc
      have hr : route (x :: y :: rest) = pm x ++ route (y :: rest) := rfl
      rw [hr, route_cons_head] at hF ⊢
      refine route_step S hF hloc ?_ ?_
      · intro p hp
        simp only [List.mem_toFinset, List.mem_map] at hp
        obtain ⟨b, hb', rfl⟩ := hp
        exact hb b hb'
      · rw [← route_cons_head]
        exact steps_ok S hphysics (y :: rest) _ (by rw [route_cons_head]; exact hF.next) hs

theorem mtail_cons : ∀ i : ℕ, ∃ r, mtail i = (.M, (i : ℤ)) :: r
  | 0 => ⟨_, rfl⟩
  | _ + 1 => ⟨_, rfl⟩

theorem qtail_cons (c : ℤ) : ∀ k : ℕ, ∃ r, qtail c k = (.Q, c) :: r
  | 0 => ⟨_, rfl⟩
  | _ + 1 => ⟨_, rfl⟩

theorem wtail_cons (c : ℤ) : ∀ k : ℕ, ∃ r, wtail c k = (.W, c) :: r
  | 0 => ⟨_, rfl⟩
  | _ + 1 => ⟨_, rfl⟩

theorem mem_blockerSet {n m : ℕ} {c : Cell} (h : c ∈ blockers n m) : cellPos c ∈ blockerSet n m :=
  List.mem_toFinset.mpr (List.mem_map_of_mem h)

theorem guides_mem : ∀ (k j : ℕ), 1 ≤ j → j ≤ k → addCell (col (j : ℤ)) (bCell .guide) ∈ guides k
  | 0, j, h1, h2 => absurd h2 (by omega)
  | k + 1, j, h1, h2 => by
      rcases Nat.lt_or_ge j (k + 1) with h | h
      · exact List.mem_cons_of_mem _ (guides_mem k j h1 (by omega))
      · obtain rfl : j = k + 1 := by omega
        exact List.mem_cons_self

theorem marks_mem (top : ℤ) : ∀ (k j : ℕ), j < k → addCell (col (top - j)) (bCell .mark) ∈
    marks top k
  | 0, _, h => absurd h (by omega)
  | k + 1, j, h => by
      rcases Nat.lt_or_ge j k with h' | h'
      · exact List.mem_cons_of_mem _ (marks_mem top k j h')
      · obtain rfl : j = k := by omega
        exact List.mem_cons_self

theorem guides_inv : ∀ (k : ℕ) (c : Cell), c ∈ guides k →
    ∃ j : ℕ, 1 ≤ j ∧ j ≤ k ∧ c = addCell (col (j : ℤ)) (bCell .guide)
  | 0, _, h => by simp [guides] at h
  | k + 1, c, h => by
      rcases List.mem_cons.mp h with rfl | h
      · exact ⟨k + 1, by omega, le_rfl, rfl⟩
      · obtain ⟨j, h1, h2, rfl⟩ := guides_inv k c h
        exact ⟨j, h1, by omega, rfl⟩

theorem marks_inv (top : ℤ) : ∀ (k : ℕ) (c : Cell), c ∈ marks top k →
    ∃ j : ℕ, j < k ∧ c = addCell (col (top - j)) (bCell .mark)
  | 0, _, h => by simp [marks] at h
  | k + 1, c, h => by
      rcases List.mem_cons.mp h with rfl | h
      · exact ⟨k, by omega, rfl⟩
      · obtain ⟨j, h1, rfl⟩ := marks_inv top k c h
        exact ⟨j, by omega, rfl⟩

theorem blockers_inv {n m : ℕ} {c : Cell} (h : c ∈ blockers n m) :
    ∃ b a, RB n m b a ∧ c = addCell (col a) (bCell b) := by
  simp only [blockers, List.mem_cons, List.mem_append] at h
  rcases h with rfl | rfl | rfl | h | h
  · exact ⟨.qfork, _, rfl, rfl⟩
  · exact ⟨.drp, _, rfl, rfl⟩
  · exact ⟨.bw, _, rfl, rfl⟩
  · obtain ⟨j, h1, h2, rfl⟩ := guides_inv _ _ h
    exact ⟨.guide, _, ⟨by omega, by omega⟩, rfl⟩
  · obtain ⟨j, h1, rfl⟩ := marks_inv _ _ _ h
    exact ⟨.mark, _, ⟨by omega, by omega⟩, rfl⟩

theorem two_blk {occ : Finset (Position 3)} {c : ℤ} {u₁ u₂ : Cell}
    (h₁ : cp c u₁ ∈ occ) (h₂ : cp c u₂ ∈ occ) : ∀ b ∈ [u₁, u₂], cp c b ∈ occ := by
  intro b hb
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl
  · exact h₁
  · exact h₂

theorem one_blk {occ : Finset (Position 3)} {c : ℤ} {u : Cell}
    (h : cp c u ∈ occ) : ∀ b ∈ [u], cp c b ∈ occ := by
  intro b hb
  rw [List.mem_singleton] at hb
  rw [hb]
  exact h

/-- **Q6SEAL**: the periods `W@c … W@c-k`, the head and the exit. -/
theorem stepsW (xc : ℤ) : ∀ (k : ℕ) (c : ℤ) (occ : Finset (Position 3)), xc = c - k →
    cp c (30, 18, -16) ∈ occ →
    (∀ j : ℕ, j < k → cp (c - j) (bCell .mark) ∈ occ) →
    cp (c - k) (bCell .bw) ∈ occ →
    Steps occ (wtail c k ++ [(.X, xc)])
  | 0, c, occ, hx, hprev, _, hbw => by
      show Steps occ ((.W, c) :: (.HS, c) :: [(.X, xc)])
      refine steps_cons2.mpr ⟨by simp only [dOf_WHS] <;> omega, chk_WHS,
          two_blk (u₁ := (-2, 18, -15)) ?_ hprev, ?_⟩
      · simpa [bCell] using hbw
      refine steps_cons2.mpr ⟨by simp only [dOf_HSX] <;> omega, chk_HSX,
          one_blk (u := (-2, 18, -16)) ?_, steps_X⟩
      exact Finset.mem_union_right _ (mem_pm .W c mem_seal.2)
  | k + 1, c, occ, hx, hprev, hmark, hbw => by
      obtain ⟨r, hr⟩ := wtail_cons (c - 1) k
      show Steps occ ((.W, c) :: (wtail (c - 1) k ++ [(.X, xc)]))
      rw [hr, List.cons_append]
      refine steps_cons2.mpr ⟨by simp only [dOf_WW] <;> omega, chk_WW,
        two_blk (u₁ := (-3, 18, -16)) (by simpa [bCell] using hmark 0 (by omega)) hprev, ?_⟩
      rw [← List.cons_append, ← hr]
      refine stepsW xc k (c - 1) _ (by omega) ?_ ?_ ?_
      · rw [cp_shift (c - 1) c 30 18 (-16) (-2) (by ring)]
        exact Finset.mem_union_right _ (mem_pm .W c mem_seal.2)
      · intro j hj
        rw [show c - 1 - (j : ℤ) = c - ((j + 1 : ℕ) : ℤ) by omega]
        exact Finset.mem_union_left _ (hmark (j + 1) (by omega))
      · rw [show c - 1 - (k : ℤ) = c - ((k + 1 : ℕ) : ℤ) by omega]
        exact Finset.mem_union_left _ hbw

/-- **Q6RET and Q6SEAL**: the periods `Q@c … Q@c+k`, the terminal, the seal. -/
theorem stepsQ (m : ℕ) (w xc : ℤ) : ∀ (k : ℕ) (c : ℤ) (occ : Finset (Position 3)),
    w + 2 = c + k → xc = w - m →
    cp c (-32, 19, -1) ∈ occ →
    (∀ j : ℕ, j < k → cp (c + j) (-1, 19, -1) ∈ occ) →
    cp (c + k) (0, 18, -1) ∈ occ →
    (∀ j : ℕ, j ≤ m → cp (w + 1 - j) (bCell .mark) ∈ occ) →
    cp (w - m) (bCell .bw) ∈ occ →
    Steps occ (qtail c k ++ (wtail w m ++ [(.X, xc)]))
  | 0, c, occ, hw, hx, hprev, _, hF, hmark, hbw => by
      obtain ⟨r, hr⟩ := wtail_cons w m
      show Steps occ ((.Q, c) :: (.TC, c - 1) :: (wtail w m ++ [(.X, xc)]))
      rw [hr, List.cons_append]
      refine steps_cons2.mpr ⟨by simp only [dOf_QTC] <;> omega, chk_QTC,
        two_blk (u₁ := (-32, 19, -1)) (u₂ := (0, 18, -1)) hprev (by simpa using hF), ?_⟩
      have hwc : w = c - 2 := by omega
      refine steps_cons2.mpr ⟨by simp only [dOf_TCW] <;> omega, chk_TCW,
        two_blk (u₁ := (-3, 18, -16)) (u₂ := (32, 19, -1)) ?_ ?_, ?_⟩
      · rw [show c - 1 = w + 1 - ((0 : ℕ) : ℤ) by omega]
        exact Finset.mem_union_left _ (hmark 0 (Nat.zero_le _))
      · rw [cp_shift (c - 1) c 32 19 (-1) 0 (by ring)]
        exact Finset.mem_union_right _ (mem_pm .Q c mem_Q_prev.2)
      rw [← List.cons_append, ← hr]
      refine stepsW xc m w _ hx ?_ ?_ ?_
      · rw [cp_shift w (c - 1) 30 18 (-16) (-2) (by rw [hwc]; ring)]
        exact Finset.mem_union_right _ (mem_pm .TC (c - 1) mem_seal.1)
      · intro j hj
        rw [show w - (j : ℤ) = w + 1 - ((j + 1 : ℕ) : ℤ) by omega]
        exact Finset.mem_union_left _ (Finset.mem_union_left _ (hmark (j + 1) (by omega)))
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ hbw)
  | k + 1, c, occ, hw, hx, hprev, hM, hF, hmark, hbw => by
      obtain ⟨r, hr⟩ := qtail_cons (c + 1) k
      show Steps occ ((.Q, c) :: (qtail (c + 1) k ++ (wtail w m ++ [(.X, xc)])))
      rw [hr, List.cons_append]
      refine steps_cons2.mpr ⟨by simp only [dOf_QQ] <;> omega, chk_QQ,
        two_blk (u₁ := (-32, 19, -1)) (u₂ := (-1, 19, -1)) hprev
          (by simpa using hM 0 (by omega)), ?_⟩
      rw [← List.cons_append, ← hr]
      refine stepsQ m w xc k (c + 1) _ (by omega) hx ?_ ?_ ?_ ?_ ?_
      · rw [cp_shift (c + 1) c (-32) 19 (-1) 0 (by ring)]
        exact Finset.mem_union_right _ (mem_pm .Q c mem_Q_prev.2)
      · intro j hj
        rw [show c + 1 + (j : ℤ) = c + ((j + 1 : ℕ) : ℤ) by omega]
        exact Finset.mem_union_left _ (hM (j + 1) (by omega))
      · rw [show c + 1 + (k : ℤ) = c + ((k + 1 : ℕ) : ℤ) by omega]
        exact Finset.mem_union_left _ hF
      · intro j hj
        exact Finset.mem_union_left _ (hmark j hj)
      · exact Finset.mem_union_left _ hbw

/-- **The working reset from column `i` down, Q6RET and Q6SEAL.** -/
theorem stepsM (n m : ℕ) : ∀ (i : ℕ) (occ : Finset (Position 3)), i ≤ n →
    cp i (31, 8, 5) ∈ occ →
    (∀ j : ℕ, 1 ≤ j → j ≤ i → cp j (bCell .guide) ∈ occ) →
    cp 0 (bCell .drp) ∈ occ →
    (∀ j : ℕ, i < j → j ≤ n → cp ((j : ℤ) + 1) (-1, 19, -1) ∈ occ) →
    cp ((n : ℤ) + 2) (0, 18, -1) ∈ occ →
    (∀ j : ℕ, j ≤ m → cp ((n : ℤ) + 1 - j) (bCell .mark) ∈ occ) →
    cp ((n : ℤ) - m) (bCell .bw) ∈ occ →
    Steps occ (mtail i ++ (qtail 2 n ++ (wtail n m ++ [(.X, (n : ℤ) - m)])))
  | 0, occ, _, hprev, _, hdrp, hlong, hFr, hmark, hbw => by
      obtain ⟨r, hr⟩ := qtail_cons 2 n
      show Steps occ ((.M, 0) :: (.HE, 1) :: (qtail 2 n ++ (wtail n m ++ [(.X, (n : ℤ) - m)])))
      rw [hr, List.cons_append]
      refine steps_cons2.mpr ⟨by simp only [dOf_MHE] <;> omega, chk_MHE,
        two_blk (u₁ := (-1, 8, 4)) (u₂ := (31, 8, 5)) hdrp (by simpa using hprev), ?_⟩
      refine steps_cons2.mpr ⟨by simp only [dOf_HEQ] <;> omega, chk_HEQ,
        two_blk (u₁ := (-33, 8, 5)) (u₂ := (-1, 19, -1)) ?_ ?_, ?_⟩
      · rw [cp_shift 1 0 (-33) 8 5 (-1) (by ring)]
        exact Finset.mem_union_right _ (mem_pm .M 0 mem_fork.2.2)
      · rw [cp_shift 1 0 (-1) 19 (-1) 31 (by ring)]
        exact Finset.mem_union_right _ (mem_pm .M 0 mem_M_reader)
      rw [← List.cons_append, ← hr]
      refine stepsQ m n _ n 2 _ (by ring) rfl ?_ ?_ ?_ ?_ ?_
      · rw [cp_shift 2 1 (-32) 19 (-1) 0 (by ring)]
        exact Finset.mem_union_right _ (mem_pm .HE 1 mem_Q_prev.1)
      · intro j hj
        rw [show (2 : ℤ) + j = ((j + 1 : ℕ) : ℤ) + 1 by omega]
        exact Finset.mem_union_left _ (Finset.mem_union_left _
            (hlong (j + 1) (by omega) (by omega)))
      · rw [show (2 : ℤ) + n = (n : ℤ) + 2 by ring]
        exact Finset.mem_union_left _ (Finset.mem_union_left _ hFr)
      · intro j hj
        exact Finset.mem_union_left _ (Finset.mem_union_left _ (hmark j hj))
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ hbw)
  | i + 1, occ, hi, hprev, hguide, hdrp, hlong, hFr, hmark, hbw => by
      obtain ⟨r, hr⟩ := mtail_cons i
      show Steps occ ((.M, ((i + 1 : ℕ) : ℤ)) ::
        (mtail i ++ (qtail 2 n ++ (wtail n m ++ [(.X, (n : ℤ) - m)]))))
      rw [hr, List.cons_append]
      refine steps_cons2.mpr ⟨by simp only [dOf_MM] <;> omega, chk_MM,
        two_blk (u₁ := (-1, 8, 6)) (u₂ := (31, 8, 5)) (hguide (i + 1) (by omega) le_rfl) hprev, ?_⟩
      rw [← List.cons_append, ← hr]
      refine stepsM n m i _ (by omega) ?_ ?_ ?_ ?_ ?_ ?_ ?_
      · rw [cp_shift i ((i + 1 : ℕ) : ℤ) 31 8 5 (-1) (by omega)]
        exact Finset.mem_union_right _ (mem_pm .M _ mem_fork.2.2)
      · intro j h1 h2
        exact Finset.mem_union_left _ (hguide j h1 (by omega))
      · exact Finset.mem_union_left _ hdrp
      · intro j h1 h2
        rcases Nat.lt_or_ge (i + 1) j with h | h
        · exact Finset.mem_union_left _ (hlong j h h2)
        · obtain rfl : j = i + 1 := by omega
          rw [cp_shift (((i + 1 : ℕ) : ℤ) + 1) ((i + 1 : ℕ) : ℤ) (-1) 19 (-1) 31 (by ring)]
          exact Finset.mem_union_right _ (mem_pm .M _ mem_M_reader)
      · exact Finset.mem_union_left _ hFr
      · intro j hj
        exact Finset.mem_union_left _ (hmark j hj)
      · exact Finset.mem_union_left _ hbw

/-- **The step invariant of the whole chain** from the external blockers. -/
theorem steps_full (n m : ℕ) : Steps (blockerSet n m) (full n m) := by
  obtain ⟨r, hr⟩ := mtail_cons n
  show Steps _ ((.P, (n : ℤ) + 2) :: (.F, (n : ℤ) + 1) ::
    (mtail n ++ (qtail 2 n ++ (wtail n m ++ [(.X, (n : ℤ) - m)]))))
  rw [hr, List.cons_append]
  have hguide : ∀ j : ℕ, 1 ≤ j → j ≤ n + 2 → cp j (bCell .guide) ∈ blockerSet n m := fun j h1 h2 =>
    mem_blockerSet (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_append_left _ (guides_mem _ j h1 h2)))))
  have hmark : ∀ j : ℕ, j ≤ m → cp ((n : ℤ) + 1 - j) (bCell .mark) ∈ blockerSet n m :=
    fun j hj => mem_blockerSet (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ (List.mem_append_right _ (marks_mem _ _ j (by omega))))))
  have hqfork : cp ((n : ℤ) + 2) (bCell .qfork) ∈ blockerSet n m :=
    mem_blockerSet List.mem_cons_self
  have hdrp : cp 0 (bCell .drp) ∈ blockerSet n m :=
    mem_blockerSet (List.mem_cons_of_mem _ List.mem_cons_self)
  have hbw : cp ((n : ℤ) - m) (bCell .bw) ∈ blockerSet n m :=
    mem_blockerSet (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  refine steps_cons2.mpr ⟨by simp only [dOf_PF] <;> omega, chk_PF,
    two_blk (u₁ := (-1, 1, 0)) (u₂ := (-1, 8, 6)) hqfork ?_, ?_⟩
  · have := hguide (n + 2) (by omega) le_rfl
    push_cast at this
    exact this
  refine steps_cons2.mpr ⟨by simp only [dOf_FM] <;> omega, chk_FM,
    two_blk (u₁ := (-1, 8, 6)) (u₂ := (31, 8, 5)) ?_ ?_, ?_⟩
  · have := hguide (n + 1) (by omega) (by omega)
    push_cast at this
    exact Finset.mem_union_left _ this
  · rw [cp_shift ((n : ℤ) + 1) ((n : ℤ) + 2) 31 8 5 (-1) (by ring)]
    exact Finset.mem_union_right _ (mem_pm .P _ mem_fork.1)
  rw [← List.cons_append, ← hr]
  refine stepsM n m n _ le_rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rw [cp_shift n ((n : ℤ) + 1) 31 8 5 (-1) (by ring)]
    exact Finset.mem_union_right _ (mem_pm .F _ mem_fork.2.1)
  · intro j h1 h2
    exact Finset.mem_union_left _ (Finset.mem_union_left _ (hguide j h1 (by omega)))
  · exact Finset.mem_union_left _ (Finset.mem_union_left _ hdrp)
  · intro j h1 h2
    exact absurd h2 (by omega)
  · rw [cp_shift ((n : ℤ) + 2) ((n : ℤ) + 1) 0 18 (-1) 32 (by ring)]
    exact Finset.mem_union_right _ (mem_pm .F _ mem_F_stop)
  · intro j hj
    exact Finset.mem_union_left _ (Finset.mem_union_left _ (hmark j hj))
  · exact Finset.mem_union_left _ (Finset.mem_union_left _ hbw)

theorem mem_mtail : ∀ (i : ℕ) (x : CKind × ℤ), x ∈ mtail i →
    (x.1 = .M ∧ 0 ≤ x.2 ∧ x.2 ≤ i) ∨ x = (.HE, 1)
  | 0, x, h => by
      simp only [mtail, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl
      · exact Or.inl ⟨rfl, le_rfl, by simp⟩
      · exact Or.inr rfl
  | i + 1, x, h => by
      rcases List.mem_cons.mp h with rfl | h
      · exact Or.inl ⟨rfl, by dsimp only; omega, le_rfl⟩
      · rcases mem_mtail i x h with ⟨h1, h2, h3⟩ | h
        · exact Or.inl ⟨h1, h2, by omega⟩
        · exact Or.inr h

theorem mem_qtail : ∀ (k : ℕ) (c : ℤ) (x : CKind × ℤ), x ∈ qtail c k →
    (x.1 = .Q ∧ c ≤ x.2 ∧ x.2 ≤ c + k) ∨ x = (.TC, c + k - 1)
  | 0, c, x, h => by
      simp only [qtail, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl
      · exact Or.inl ⟨rfl, le_rfl, by simp⟩
      · exact Or.inr (by simp)
  | k + 1, c, x, h => by
      rcases List.mem_cons.mp h with rfl | h
      · exact Or.inl ⟨rfl, le_rfl, by dsimp only; omega⟩
      · rcases mem_qtail k (c + 1) x h with ⟨h1, h2, h3⟩ | h
        · exact Or.inl ⟨h1, by omega, by omega⟩
        · exact Or.inr (by rw [h]; congr 1; omega)

theorem mem_wtail : ∀ (k : ℕ) (c : ℤ) (x : CKind × ℤ), x ∈ wtail c k →
    (x.1 = .W ∧ c - k ≤ x.2 ∧ x.2 ≤ c) ∨ x = (.HS, c - k)
  | 0, c, x, h => by
      simp only [wtail, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl
      · exact Or.inl ⟨rfl, by simp, le_rfl⟩
      · exact Or.inr (by simp)
  | k + 1, c, x, h => by
      rcases List.mem_cons.mp h with rfl | h
      · exact Or.inl ⟨rfl, by dsimp only; omega, le_rfl⟩
      · rcases mem_wtail k (c - 1) x h with ⟨h1, h2, h3⟩ | h
        · exact Or.inl ⟨h1, by omega, by omega⟩
        · exact Or.inr (by rw [h]; congr 1; omega)

theorem nodup_mtail : ∀ i : ℕ, (mtail i).Nodup
  | 0 => by decide
  | i + 1 => by
      refine List.nodup_cons.mpr ⟨fun h => ?_, nodup_mtail i⟩
      rcases mem_mtail i _ h with ⟨_, _, h3⟩ | h
      · dsimp only at h3; omega
      · simp at h

theorem nodup_qtail : ∀ (k : ℕ) (c : ℤ), (qtail c k).Nodup
  | 0, c => by
      refine List.nodup_cons.mpr ⟨?_, List.nodup_singleton _⟩
      simp
  | k + 1, c => by
      refine List.nodup_cons.mpr ⟨fun h => ?_, nodup_qtail k (c + 1)⟩
      rcases mem_qtail k (c + 1) _ h with ⟨_, h2, _⟩ | h
      · dsimp only at h2; omega
      · simp at h

theorem nodup_wtail : ∀ (k : ℕ) (c : ℤ), (wtail c k).Nodup
  | 0, c => by
      refine List.nodup_cons.mpr ⟨?_, List.nodup_singleton _⟩
      simp
  | k + 1, c => by
      refine List.nodup_cons.mpr ⟨fun h => ?_, nodup_wtail k (c - 1)⟩
      rcases mem_wtail k (c - 1) _ h with ⟨_, _, h3⟩ | h
      · dsimp only at h3; omega
      · simp at h

theorem mem_full {n m : ℕ} {x : CKind × ℤ} (h : x ∈ full n m) : R n m x.1 x.2 := by
  simp only [full, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | h | h | h | rfl
  · exact rfl
  · exact rfl
  · rcases mem_mtail n x h with ⟨h1, h2, h3⟩ | rfl
    · obtain ⟨k, a⟩ := x
      simp only at h1 h2 h3
      subst h1
      exact And.intro h2 h3
    · exact rfl
  · rcases mem_qtail n 2 x h with ⟨h1, h2, h3⟩ | rfl
    · obtain ⟨k, a⟩ := x
      simp only at h1 h2 h3
      subst h1
      exact And.intro h2 (by omega)
    · show (2 : ℤ) + n - 1 = n + 1
      ring
  · rcases mem_wtail m n x h with ⟨h1, h2, h3⟩ | rfl
    · obtain ⟨k, a⟩ := x
      simp only at h1 h2 h3
      subst h1
      exact And.intro h2 h3
    · exact rfl
  · exact rfl

theorem nodup_full (n m : ℕ) : (full n m).Nodup := by
  unfold full
  have hM := nodup_mtail n
  have hQ := nodup_qtail n 2
  have hW := nodup_wtail m n
  have kM : ∀ x ∈ mtail n, x.1 = .M ∨ x.1 = .HE := fun x h => by
    rcases mem_mtail n x h with ⟨h1, _⟩ | rfl
    · exact Or.inl h1
    · exact Or.inr rfl
  have kQ : ∀ x ∈ qtail 2 n, x.1 = .Q ∨ x.1 = .TC := fun x h => by
    rcases mem_qtail n 2 x h with ⟨h1, _⟩ | rfl
    · exact Or.inl h1
    · exact Or.inr rfl
  have kW : ∀ x ∈ wtail n m, x.1 = .W ∨ x.1 = .HS := fun x h => by
    rcases mem_wtail m n x h with ⟨h1, _⟩ | rfl
    · exact Or.inl h1
    · exact Or.inr rfl
  have kX : ∀ x ∈ [((CKind.X, (n : ℤ) - m) : CKind × ℤ)], x.1 = .X := fun x h => by
    rw [List.mem_singleton] at h
    rw [h]
  have kR : ∀ x ∈ mtail n ++ (qtail 2 n ++ (wtail n m ++ [(.X, (n : ℤ) - m)])),
      x.1 ≠ .P ∧ x.1 ≠ .F := by
    intro x hx
    simp only [List.mem_append] at hx
    rcases hx with h | h | h | h
    · rcases kM x h with e | e <;> rw [e] <;> exact ⟨nofun, nofun⟩
    · rcases kQ x h with e | e <;> rw [e] <;> exact ⟨nofun, nofun⟩
    · rcases kW x h with e | e <;> rw [e] <;> exact ⟨nofun, nofun⟩
    · rw [kX x h]; exact ⟨nofun, nofun⟩
  refine List.nodup_cons.mpr ⟨?_, List.nodup_cons.mpr ⟨?_, ?_⟩⟩
  · intro h
    rcases List.mem_cons.mp h with h | h
    · simp at h
    · exact (kR _ h).1 rfl
  · intro h
    exact (kR _ h).2 rfl
  refine List.nodup_append.mpr ⟨hM, List.nodup_append.mpr ⟨hQ, List.nodup_append.mpr
    ⟨hW, List.nodup_singleton _, ?_⟩, ?_⟩, ?_⟩
  · intro a ha b hb heq
    rw [← heq] at hb
    rcases kW a ha with e | e <;> rw [kX a hb] at e <;> exact absurd e (by decide)
  · intro a ha b hb heq
    rw [← heq] at hb
    simp only [List.mem_append] at hb
    rcases hb with hb | hb
    · rcases kQ a ha with e | e <;> rcases kW a hb with e' | e' <;> rw [e] at e' <;>
        exact absurd e' (by decide)
    · rcases kQ a ha with e | e <;> rw [kX a hb] at e <;> exact absurd e (by decide)
  · intro a ha b hb heq
    rw [← heq] at hb
    simp only [List.mem_append] at hb
    rcases hb with hb | hb | hb
    · rcases kM a ha with e | e <;> rcases kQ a hb with e' | e' <;> rw [e] at e' <;>
        exact absurd e' (by decide)
    · rcases kM a ha with e | e <;> rcases kW a hb with e' | e' <;> rw [e] at e' <;>
        exact absurd e' (by decide)
    · rcases kM a ha with e | e <;> rw [kX a hb] at e <;> exact absurd e (by decide)

theorem sepX_sound {bad : ℤ → Bool} {L1 L2 : List Cell} (h : sepX bad L1 L2 = true)
    {p q : Cell} (hp : p ∈ L1) (hq : q ∈ L2) {a b : ℤ} (hbad : bad (b - a) = true) :
    cp a p ≠ cp b q := by
  intro heq
  have heq' := cellPos_injective heq
  simp only [addCell, col, Prod.mk.injEq] at heq'
  obtain ⟨hx, hy, hz⟩ := heq'
  have hy' : p.2.1 = q.2.1 := by omega
  have hz' : p.2.2 = q.2.2 := by omega
  have hh := List.all_eq_true.mp (List.all_eq_true.mp h p hp) q hq
  have hd : p.1 - q.1 = 32 * (b - a) := by omega
  have hmod : (p.1 - q.1) % 32 = 0 := by rw [hd]; exact Int.mul_emod_right _ _
  have hdiv : (p.1 - q.1) / 32 = b - a := by
    rw [hd]; exact Int.mul_ediv_cancel_left _ (by norm_num)
  simp [hy', hz', hmod, hdiv, hbad] at hh

/-- **The column ranges exclude every template clash.** -/
theorem no_clash {n m : ℕ} (k k' : CKind) (a b : ℤ) (ha : R n m k a) (hb : R n m k' b) :
    clashB k k' (b - a) = false := by
  cases k <;> cases k' <;> simp only [R] at ha hb <;>
    first
    | rfl
    | (apply decide_eq_false; omega)

theorem badT_of {n m : ℕ} {x y : CKind × ℤ} (hx : R n m x.1 x.2) (hy : R n m y.1 y.2)
    (hne : x ≠ y) : badT x.1 y.1 (y.2 - x.2) = true := by
  obtain ⟨k, a⟩ := x
  obtain ⟨k', b⟩ := y
  unfold badT
  rw [no_clash k k' a b hx hy]
  by_cases hk : k = k'
  · subst hk
    have hd : b - a ≠ 0 := fun h => hne (by rw [show b = a by omega])
    rw [decide_eq_false hd]
    simp
  · rw [decide_eq_false hk]
    simp

theorem no_bclash {n m : ℕ} (bk : BKind) (k : CKind) (a b : ℤ) (ha : RB n m bk a)
    (hb : R n m k b) : bclashB bk k (b - a) = false := by
  cases bk <;> cases k <;> simp only [RB, R] at ha hb <;>
    first
    | rfl
    | (apply decide_eq_false; omega)

theorem pm_fst (x : CKind × ℤ) : (pm x).map Prod.fst = (cellsK x.1).map (cp x.2) := by
  simp only [pm, mv, atL, cellsK, List.map_map]
  rfl

theorem mem_route {p : Position 3} : ∀ {pl : List (CKind × ℤ)},
    p ∈ (route pl).map Prod.fst → ∃ x ∈ pl, p ∈ (pm x).map Prod.fst
  | [], h => by simp [route] at h
  | x :: r, h => by
      rw [show route (x :: r) = pm x ++ route r from rfl, List.map_append, List.mem_append] at h
      rcases h with h | h
      · exact ⟨x, List.mem_cons_self, h⟩
      · obtain ⟨y, hy, hp⟩ := mem_route h
        exact ⟨y, List.mem_cons_of_mem _ hy, hp⟩

theorem route_nodup : ∀ (pl : List (CKind × ℤ)), pl.Nodup →
    (∀ x ∈ pl, ∀ y ∈ pl, x ≠ y → ∀ p ∈ (pm x).map Prod.fst, p ∉ (pm y).map Prod.fst) →
    ((route pl).map Prod.fst).Nodup
  | [], _, _ => List.nodup_nil
  | x :: r, hnd, hdisj => by
      rw [show route (x :: r) = pm x ++ route r from rfl, List.map_append, List.nodup_append]
      obtain ⟨hx, hr⟩ := List.nodup_cons.mp hnd
      refine ⟨?_, route_nodup r hr (fun a ha b hb => hdisj a (List.mem_cons_of_mem _ ha) b
        (List.mem_cons_of_mem _ hb)), ?_⟩
      · rw [pm_fst]
        exact (chk_nodup x.1).map (cp_injective x.2)
      · intro p hp q hq hpq
        subst hpq
        obtain ⟨y, hy, hq⟩ := mem_route hq
        exact hdisj x List.mem_cons_self y (List.mem_cons_of_mem _ hy)
          (by rintro rfl; exact hx hy) p hp hq

/-- **The chain and its exit are fresh for the blocker set.** -/
theorem chain_fresh (n m : ℕ) : Fresh (blockerSet n m) (route (full n m)) := by
  refine ⟨route_nodup _ (nodup_full n m) ?_, ?_⟩
  · intro x hx y hy hne p hp hq
    rw [pm_fst] at hp hq
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hp
    obtain ⟨v, hv, hv'⟩ := List.mem_map.mp hq
    exact sepX_sound (chk_sep x.1 y.1) hu hv (badT_of (mem_full hx) (mem_full hy) hne) hv'.symm
  · intro mvx hmv hmem
    obtain ⟨y, hy, hq⟩ := mem_route (List.mem_map_of_mem (f := Prod.fst) hmv)
    rw [pm_fst] at hq
    obtain ⟨v, hv, hv'⟩ := List.mem_map.mp hq
    rw [blockerSet, List.mem_toFinset] at hmem
    obtain ⟨c, hc, hce⟩ := List.mem_map.mp hmem
    obtain ⟨bk, a, hra, rfl⟩ := blockers_inv hc
    have hbad : (fun d => !(bclashB bk y.1 d)) (y.2 - a) = true := by
      simp [no_bclash bk y.1 a y.2 hra (mem_full hy)]
    exact sepX_sound (chk_bsep bk y.1) List.mem_cons_self hv hbad (hce.trans hv'.symm)

/-- **The whole-stock route certificate of the chain.** -/
theorem chain_routeOK_proof (S : System 3 Label) (hphysics : S.glue = physics labelCount) (n m : ℕ) :
    RouteOK S idx (blockerSet n m) (route (full n m)) :=
  steps_ok S hphysics _ _ (chain_fresh n m) (steps_full n m)

end Tile.Construction.Chain.Chain



end

section
open Tile in
open Tile.Construction in
open Tile.Construction.Chain in
open Tile.Construction.Chain.Chain in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Checker.FiniteSingletonTrace in
open Tile.Checker.TreeStock in
open Tile.Construction.Prefix.Q6serGen in
open Tile.Construction.Prefix.PrefixReader (tileOf headTile) in
open Tile.Construction.Probe.Probe (probeDriver luTile) in
theorem solution :
    ∀ (S : System 3 Label) (hphysics : S.glue = physics labelCount) (n m : ℕ),
    RouteOK S idx (blockerSet n m) (route (full n m)) :=
  @Tile.Construction.Chain.Chain.chain_routeOK_proof
end
