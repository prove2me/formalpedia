-- Prove2me | solution 1 for Tile.Construction.Orientation.Delay.native_case
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-27T15:54:28.763529+00:00
-- url     : https://prove2.me/submissions/dcb4cc86-276e-4b88-9285-bfd3f496d028

import Definitions.hex_fd.hex_c4.Def_Tile_Construction_Orientation_DepositBlock_grp
import Theorems.hex_95.hex_84.Thm_Tile_Construction_Passes_Delay_StationRoute_wholeStation_route
import Definitions.hex_63.hex_82.Def_Tile_Construction_Passes_Delay_SerialClassifier
import Theorems.hex_e3.hex_d1.Thm_Tile_Construction_Passes_Delay_TailRegistration_star_retained_fibre
import Theorems.hex_f7.hex_61.Thm_Tile_Construction_Passes_Delay_DepositRepairFibres_continuing_tail_fibre
import Theorems.hex_00.hex_8f.Thm_Tile_Construction_Passes_Delay_IdleRegistration_star_idle_edge_fibre
import Theorems.hex_ad.hex_d5.Thm_Tile_Construction_Passes_Delay_StationRegistration_star_station_fibre
import Theorems.hex_3a.hex_44.Thm_Tile_Construction_Passes_Delay_DepositSignature_noAt_taggedSpell
import Theorems.hex_f6.hex_cb.Thm_Tile_Construction_Passes_Delay_TailRegistration_star_lo3_fibre
import Theorems.hex_d6.hex_b1.Thm_Tile_Construction_Passes_Delay_DepositOldBoundary_F_query_fibre
import Theorems.hex_c2.hex_e8.Thm_Tile_Construction_Passes_Delay_DepositOldBoundary_nonF_foreign
import Theorems.hex_75.hex_6d.Thm_Tile_Construction_Orientation_Delay_StationSupport_native_incoming
import Theorems.hex_0a.hex_73.Thm_Tile_Construction_Passes_Delay_DepositProbeTailBoundary_oldFork_faces
import Theorems.hex_33.hex_23.Thm_Tile_Construction_FrameZero_ApexSeamRepair_oldFork_mem_r5Inventory

set_option autoImplicit false
set_option relaxedAutoImplicit false

-- source: Tile.Construction.Labels.SourceLabelGrammar
section

set_option autoImplicit false

namespace Tile.Construction.Labels.SourceLabelGrammar

open Tile.Construction.Labels.SourceSpell (frame side)

theorem fin_four_cases (j : Fin 4) : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega

theorem lastChar_append (a : String) {b : String} (hb : b.toList ≠ []) :
    lastChar (a ++ b) = lastChar b := by
  unfold lastChar
  rw [String.toList_append, List.getLast?_append_of_ne_nil _ hb]

theorem penult_append (a : String) {b : String} (hb : 2 ≤ b.toList.length) :
    penult (a ++ b) = penult b := by
  unfold penult
  rw [String.toList_append, List.reverse_append, List.getElem?_append_left]
  rwa [List.length_reverse]

@[simp] theorem frame_zero (a : String) : frame a 0 = a := by
  simp [frame, Tile.Construction.Labels.SourceSpell.suffix]

theorem frame_injective (j : Fin 4) : Function.Injective (fun a => frame a j) := by
  intro a b h
  exact (String.append_left_inj _).mp h

theorem lastChar_frame {j : Fin 4} (hj : j ≠ 0) (a : String) :
    lastChar (frame a j) = some (digit j) := by
  unfold frame Tile.Construction.Labels.SourceSpell.suffix
  ((rcases fin_four_cases j with h | h | h | h <;> subst j))
  · exact absurd rfl hj
  all_goals (rw [lastChar_append _ (by decide)]; rfl)

theorem penult_frame {j : Fin 4} (hj : j ≠ 0) (a : String) :
    penult (frame a j) = some 'F' := by
  unfold frame Tile.Construction.Labels.SourceSpell.suffix
  ((rcases fin_four_cases j with h | h | h | h <;> subst j))
  · exact absurd rfl hj
  all_goals (rw [penult_append _ (by decide)]; rfl)

theorem digit_injective {j k : Fin 4} (hj : j ≠ 0) (hk : k ≠ 0)
    (h : digit j = digit k) : j = k := by
  ((rcases fin_four_cases j with h | h | h | h <;> subst j)) <;> ((rcases fin_four_cases k with h | h | h | h <;> subst k))
  all_goals first | rfl | exact absurd rfl hj | exact absurd rfl hk |
    exact absurd h (by decide)

theorem Closed.unframed {a : String} (ha : Closed a) : Unframed a := by
  intro j hj b h
  have hd : some (digit j) = some ']' := by
    rw [← lastChar_frame hj, ← h]
    exact ha
  ((rcases fin_four_cases j with h | h | h | h <;> subst j))
  · exact absurd rfl hj
  all_goals exact absurd hd (by decide)

/-- This extends frame uniqueness beyond the Closed/side-zero-shaped restriction. -/
theorem frame_eq_of_unframed {j k : Fin 4} {a b : String}
    (ha : Unframed a) (hb : Unframed b) (h : frame a j = frame b k) :
    j = k ∧ a = b := by
  by_cases hjk : j = k
  · subst k
    exact ⟨rfl, frame_injective j h⟩
  · exfalso
    by_cases hj : j = 0
    · subst j
      have hk : k ≠ 0 := fun hk => hjk hk.symm
      rw [frame_zero] at h
      exact ha k hk b h
    · by_cases hk : k = 0
      · subst k
        rw [frame_zero] at h
        exact hb j hj a h.symm
      · have hd : some (digit j) = some (digit k) := by
          rw [← lastChar_frame hj, ← lastChar_frame hk, h]
        exact hjk (digit_injective hj hk (Option.some.inj hd))

/-- Exact exclusion needed for F: non-Closed AND Unframed, not non-Closed alone. -/
theorem framed_nonclosed_ne_closed {a b : String}
    (ha : Unframed a) (hna : ¬ Closed a) (hb : Closed b) (j k : Fin 4) :
    frame a j ≠ frame b k := by
  intro h
  obtain ⟨_, hab⟩ := frame_eq_of_unframed ha (Closed.unframed hb) h
  apply hna
  rw [hab]
  exact hb

theorem unframed_of_penult {a : String} (ha : penult a ≠ some 'F') : Unframed a := by
  intro j hj b h
  exact ha (by rw [h, penult_frame hj])

/-- Arbitrary prefixes require no @-freeness or state-name hypothesis. -/
theorem suffix_nonclosed_unframed (a : String) {z : String}
    (hz : 2 ≤ z.toList.length) (hlast : lastChar z ≠ some ']')
    (hpenult : penult z ≠ some 'F') :
    ¬ Closed (a ++ z) ∧ Unframed (a ++ z) := by
  have hne : z.toList ≠ [] := by
    intro hnil
    rw [hnil] at hz
    exact (by decide : ¬ 2 ≤ ([] : List Char).length) hz
  constructor
  · intro h
    apply hlast
    change lastChar (a ++ z) = some ']' at h
    rwa [lastChar_append a hne] at h
  · apply unframed_of_penult
    rwa [penult_append a hz]

theorem mode_nonclosed_unframed (a : String) (travel : Bool) :
    ¬ Closed (a ++ (if travel then "~T" else "~D")) ∧
      Unframed (a ++ (if travel then "~T" else "~D")) := by
  apply suffix_nonclosed_unframed
  · cases travel <;> decide
  · cases travel <;> decide
  · cases travel <;> decide

theorem framed_mode_ne_closed (a : String) (travel : Bool) {b : String}
    (hb : Closed b) (j k : Fin 4) :
    frame (a ++ (if travel then "~T" else "~D")) j ≠ frame b k := by
  obtain ⟨hn, hu⟩ := mode_nonclosed_unframed a travel
  exact framed_nonclosed_ne_closed hu hn hb j k

theorem side_unframed (a : String) (s : Fin 4) : Unframed (side a s) := by
  apply unframed_of_penult
  change penult (a ++ ("#side" ++ toString s.val)) ≠ some 'F'
  rw [penult_append a (by ((rcases fin_four_cases s with h | h | h | h <;> subst s)) <;> decide)]
  ((rcases fin_four_cases s with h | h | h | h <;> subst s)) <;> decide

/-- The terminal-specific F suffix argument, valid although terminal queries are non-Closed. -/
theorem framed_mode_ne_side (a b : String) (travel : Bool) (j k s : Fin 4) :
    frame (a ++ (if travel then "~T" else "~D")) j ≠ frame (side b s) k := by
  intro h
  obtain ⟨_, hab⟩ := frame_eq_of_unframed (mode_nonclosed_unframed a travel).2
    (side_unframed b s) h
  change a ++ (if travel then "~T" else "~D") =
    b ++ ("#side" ++ toString s.val) at hab
  have hd := congrArg lastChar hab
  rw [lastChar_append a (by cases travel <;> decide),
    lastChar_append b (by ((rcases fin_four_cases s with h | h | h | h <;> subst s)) <;> decide)] at hd
  cases travel <;> ((rcases fin_four_cases s with h | h | h | h <;> subst s))
  all_goals exact absurd hd (by decide)

end Tile.Construction.Labels.SourceLabelGrammar



end

-- source: Tile.ATAM.Advance
section

namespace Tile

namespace ATAM

variable {d : ℕ} {PortState : Type*}

/-- Stepping back along the opposite direction returns to where you were. -/
@[simp]
theorem nbr_nbr_opposite (q : Geometry.Position d) (e : Geometry.Direction d) :
    nbr (nbr q e) e.opposite = q := by
  simp only [nbr, Geometry.Position.translate, Geometry.Direction.step_opposite]
  ext i
  simp

variable {Label : Type*} [DecidableEq Label]

end ATAM

end Tile



end

-- source: Tile.ATAM.Frontier
section

namespace Tile

namespace ATAM

variable {d : ℕ} {Label : Type*} [DecidableEq Label]

variable [DecidableEq (Geometry.Position d)]

omit [DecidableEq (Geometry.Position d)] in
theorem mem_incomingTiles {S : System d Label} {u t : TileType d (GluePort Label)}
    {e : Geometry.Direction d} :
    t ∈ incomingTiles S u e ↔
      t ∈ S.tileSet ∧ 0 < S.glue.interactionLaw.strength (t e.opposite) (u e) := by
  simp [incomingTiles]

variable [DecidableEq (TileType d (GluePort Label))]

end ATAM

end Tile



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

@[simp]
theorem mem_expectedPortEntries_iff
    (tileSet : Finset (PhysicalTile (d := d) (Label := Label)))
    (direction : Geometry.Direction d) (port : GluePort Label)
    (tile : PhysicalTile (d := d) (Label := Label)) :
    ((direction, port), tile) ∈ expectedPortEntries tileSet ↔
      tile ∈ tileSet ∧ tile direction = port := by
  simp [expectedPortEntries, and_comm]

/-- A checked lookup is exactly the physical inventory fibre at that face
direction and port value. -/
theorem mem_lookup_iff
    (tileSet : Finset (PhysicalTile (d := d) (Label := Label)))
    (hcheck : index.checkB tileSet = true)
    (key : PortKey (d := d) (Label := Label))
    (tile : PhysicalTile (d := d) (Label := Label)) :
    tile ∈ index.lookup key ↔
      tile ∈ tileSet ∧ tile key.1 = key.2 := by
  have htable : index.proposedEntries = expectedPortEntries tileSet :=
    of_decide_eq_true hcheck
  constructor
  · intro htile
    by_cases hkey : key ∈ index.keys
    · have hfiber : tile ∈ index.fiber key := by
        simpa [lookup, hkey] using htile
      have hentry : (key, tile) ∈ index.proposedEntries := by
        apply Finset.mem_biUnion.mpr
        refine ⟨key, hkey, ?_⟩
        exact Finset.mem_image.mpr ⟨tile, hfiber, rfl⟩
      rw [htable] at hentry
      exact (mem_expectedPortEntries_iff tileSet key.1 key.2 tile).mp hentry
    · simp [lookup, hkey] at htile
  · intro hphysical
    have hentry : (key, tile) ∈ expectedPortEntries tileSet :=
      (mem_expectedPortEntries_iff tileSet key.1 key.2 tile).mpr hphysical
    rw [← htable] at hentry
    rcases Finset.mem_biUnion.mp hentry with ⟨key', hkey', himage⟩
    rcases Finset.mem_image.mp himage with ⟨tile', htile', heq⟩
    have hkeyEq : key' = key := congrArg Prod.fst heq
    have htileEq : tile' = tile := congrArg Prod.snd heq
    subst key'
    subst tile'
    simpa [lookup, hkey'] using htile'

end PortIndex

/-- The one-time port-index check identifies the fast receiver query with the
repository's full-inventory `incomingTiles` semantics. -/
theorem indexedIncoming_eq_incomingTiles
    (S : System d Label) (index : PortIndex d Label)
    (hindex : index.checkB S.tileSet = true)
    (producer : PhysicalTile (d := d) (Label := Label))
    (out : Geometry.Direction d) :
    indexedIncoming S index producer out = incomingTiles S producer out := by
  ext candidate
  simp only [mem_incomingTiles]
  cases hport : producer out with
  | none =>
      simp [indexedIncoming, hport, GluePhysics.interactionLaw,
        GluePhysics.bond]
  | some label =>
      by_cases hpositive : 0 < S.glue.strength label
      · simp [indexedIncoming, hport, hpositive,
          PortIndex.mem_lookup_iff index S.tileSet hindex,
          GluePhysics.interactionLaw, GluePhysics.bond_pos_iff]
      · simp [indexedIncoming, hport, hpositive,
          GluePhysics.interactionLaw, GluePhysics.bond_pos_iff]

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

-- source: Tile.Construction.Passes.Delay.IndexedRoute
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.IndexedRoute

open Tile.ATAM Tile.Geometry

open Tile.Checker.FiniteSingletonTrace

theorem mem_occupiedAfter {d : Nat} {Label : Type*}
    (A : Finset (Position d)) (xs : List (PhysicalMove d Label)) (q : Position d) :
    q ∈ occupiedAfter A xs ↔ q ∈ A ∨ q ∈ xs.map Prod.fst := by
  induction xs generalizing A with
  | nil => simp [occupiedAfter]
  | cons x xs ih =>
    simpa [occupiedAfter,ih,Finset.mem_insert,or_assoc,or_left_comm,or_comm]
      using ih (insert x.1 A)

end Tile.Construction.Passes.Delay.IndexedRoute



end

-- source: Tile.Checker.RouteTransport
section

set_option autoImplicit false

namespace Tile.Checker.FiniteSingletonTrace

open Tile.ATAM Tile.Geometry

variable {d : ℕ} {Label : Type*} [DecidableEq Label]

/-- The canonical index passes the inventory check of its own stock. -/
theorem canonicalIndex_checkB (T : Finset (PhysicalTile d Label)) :
    (canonicalIndex T).checkB T = true := by
  unfold PortIndex.checkB
  apply decide_eq_true
  ext ⟨k, t⟩
  simp only [PortIndex.proposedEntries, canonicalIndex, Finset.mem_biUnion, Finset.mem_image,
    Finset.mem_filter, Prod.mk.injEq]
  constructor
  · rintro ⟨k', -, t', ⟨⟨k'', t''⟩, ⟨hmem, rfl⟩, rfl⟩, rfl, rfl⟩
    exact hmem
  · intro hmem
    exact ⟨k, ⟨(k, t), hmem, rfl⟩, t, ⟨(k, t), ⟨hmem, rfl⟩, rfl⟩, rfl, rfl⟩

variable {Label' : Type*} [DecidableEq Label']

end Tile.Checker.FiniteSingletonTrace



end

-- source: Tile.Construction.Family.Inventory
section

set_option autoImplicit false

namespace Tile.Construction.Family

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Simulation

attribute [instance] Tile.Construction.Family.Family.fintype

namespace Family

variable {Label : Type} [DecidableEq Label]

theorem gen_mem_stock (F : Family Label) (i : F.Index) : F.gen i ∈ F.stock :=
  mem_stock.2 ⟨i, rfl⟩

theorem mem_fibre {F : Family Label} {e : Direction 3} {p : GluePort Label}
    {t : PhysicalTile 3 Label} :
    t ∈ F.fibre e p ↔ t ∈ F.stock ∧ t e = p :=
  Finset.mem_filter

theorem stock_lift {Label₀ : Type} [DecidableEq Label₀] (ι : Label₀ → Label)
    (F : Family Label₀) : (F.lift ι).stock = F.stock.image (GlueLift.liftTile ι) :=
  stock_map _ F

theorem fibre_union (F G : Family Label) (e : Direction 3) (p : GluePort Label) :
    (F.union G).fibre e p = F.fibre e p ∪ G.fibre e p := by
  simp only [fibre, stock_union, Finset.filter_union]

end Family

attribute [instance] Tile.Construction.Family.Inventory.fintype

end Tile.Construction.Family

namespace Tile.Construction.Family.Inventory

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Simulation

variable {Label : Type} [DecidableEq Label]

theorem mem_fibre {I : Tile.Construction.Family.Inventory Label} {e : Direction 3}
    {p : GluePort Label}
    {t : PhysicalTile 3 Label} :
    t ∈ I.fibre e p ↔ t ∈ I.stock ∧ t e = p :=
  Finset.mem_filter

end Tile.Construction.Family.Inventory



end

-- source: Tile.Construction.Family.Frames
section

set_option autoImplicit false

namespace Tile.Construction.Family

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

namespace FrameAction

variable {Label : Type}

end FrameAction

namespace Family

variable {Label : Type} [DecidableEq Label]

theorem stock_frame (A : FrameAction Label) (k : Fin 4) (F : Family Label) :
    (F.frame A k).stock = F.stock.image (A.rotateTile k) :=
  stock_map _ _

end Family

end Tile.Construction.Family



end

-- source: Tile.Construction.Passes.Delay.West
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.West

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.Control

theorem west_faces (μ : Mode) (p : Parity) (k : DKey) (i : Fin 30) :
    westTile μ p k i xp = some (label μ p k (incoming i)) ∧
    westTile μ p k i xm = some (label μ p k (outgoing i)) := by
  constructor <;> simp [westTile, xp, xm]

end Tile.Construction.Passes.Delay.West



end

-- source: Tile.Construction.Passes.Delay.WestReceivers
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.WestReceivers

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.West

theorem incomingCode_incoming (i : Fin 30) :
    incomingCode (incoming i) = i.val := by
  by_cases hi : i.val = 0
  · simp [incoming, incomingCode, hi]
  · simp [incoming, incomingCode, hi]
    omega

theorem incoming_injective : Function.Injective incoming := by
  intro i j h
  apply Fin.ext
  have hc := congrArg incomingCode h
  simpa only [incomingCode_incoming] using hc

end Tile.Construction.Passes.Delay.WestReceivers



end

-- source: Tile.Construction.Passes.Delay.Inventory
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.Inventory

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.Station

open Tile.Construction.Passes.Delay.StructuralRouteRoles

theorem delayFamily_fibre_union (e : Direction 3)
    (p : GluePort Tile.Construction.Passes.Delay.Core.Label) :
    delayFamily.fibre e p =
      stationFamily.fibre e p ∪ routeFamily.fibre e p := by
  simp only [delayFamily, Tile.Construction.Family.Family.fibre_union]

end Tile.Construction.Passes.Delay.Inventory



end

-- source: Tile.Construction.Passes.Delay.RouteFacts
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.StructuralRouteTranslate

open Tile.Geometry Tile.Checker.TreeStock

open Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.StructuralRouteGeometry

open Tile.Construction.Passes.Delay.StructuralRoutePrefix

end Tile.Construction.Passes.Delay.StructuralRouteTranslate

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.StructuralRouteCoverage

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.West (continuing)

open Tile.Construction.Passes.Delay.StructuralRouteGeometry

open Tile.Construction.Passes.Delay.StructuralRoutePrefix

open Tile.Construction.Passes.Delay.StructuralRouteContinuation

open Tile.Construction.Passes.Delay.StructuralRouteRoles

open Tile.Construction.Passes.Delay.StructuralRouteTranslate

end Tile.Construction.Passes.Delay.StructuralRouteCoverage

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.StructuralRouteEntry

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.StructuralRouteGeometry

open Tile.Construction.Passes.Delay.StructuralRoutePrefix

open Tile.Construction.Passes.Delay.Station

open Tile.Construction.Passes.Delay.Core

theorem getElem_zero_of_head (xs : List Pt) (a : Pt)
    (h : xs.head? = some a) (hp : 0 < xs.length) :
    xs[0]'hp = a := by
  cases xs with
  | nil => simp at hp
  | cons q rest => simpa using h

theorem first_prefix_receives (μ : Mode) (p : Parity) (k : DKey)
    (hlive : k.live = true) (x y : Int) :
    prefixTile μ p k x y (firstIndex x y k hlive) ym =
      some (.resetStart μ p (.live k)) := by
  have hh := prefixPoints_head x y k hlive
  unfold prefixTile serialTile prior point firstIndex
  simp only [Fin.val_zero, Nat.zero_eq, ↓reduceIte]
  have hfirst : (prefixPoints x y k)[0]'(prefixPoints_pos x y k hlive) =
      (x,y+2,0) := by
    exact getElem_zero_of_head _ _ hh _
  have hback :
      Tile.Construction.Passes.Fan.StructuralGuide.toward
        (x,y+2,0) (x,y+1,0) = ym := by
    have hxPlus : x ≠ x + 1 := by omega
    have hxMinus : x ≠ x - 1 := by omega
    have hyPlus : y + 1 ≠ y + 2 + 1 := by omega
    have hyMinus : y + 1 = y + 2 - 1 := by omega
    have hyPlus' : y + 2 - 1 ≠ y + 2 + 1 := by omega
    simp [Tile.Construction.Passes.Fan.StructuralGuide.toward, hxPlus, hxMinus,
      hyPlus, hyMinus, hyPlus']
  rw [hfirst, hback]
  simp

end Tile.Construction.Passes.Delay.StructuralRouteEntry

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.StructuralSerialReceivers

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.StructuralRoutePrefix

theorem serialTile_ne_face (xs : List Pt) (producer : Pt)
    (incoming : Tile.Construction.Passes.Delay.Core.Label)
    (edge : Nat → Tile.Construction.Passes.Delay.Core.Label)
    (finalPort : Option (Direction 3 × Tile.Construction.Passes.Delay.Core.Label))
    (i : Fin xs.length) (g : Tile.Construction.Passes.Delay.Core.Label)
    (e : Direction 3) (hin : incoming ≠ g)
    (hedge : ∀ k, edge k ≠ g)
    (hfinal : ∀ d l, finalPort = some (d,l) → e = d → l ≠ g) :
    serialTile xs producer incoming edge finalPort i e ≠ some g := by
  intro hface
  by_cases he : e = Tile.Construction.Passes.Fan.StructuralGuide.toward
      (point xs i) (prior xs producer i)
  · simp only [serialTile, he, ↓reduceIte] at hface
    by_cases hz : i.val = 0
    · simp only [hz, ↓reduceIte] at hface
      exact hin (Option.some.inj hface)
    · simp only [hz, ↓reduceIte] at hface
      exact hedge _ (Option.some.inj hface)
  · simp only [serialTile, he, ↓reduceIte] at hface
    by_cases hn : i.val + 1 < xs.length
    · simp only [hn, dite_true] at hface
      by_cases hd : e = Tile.Construction.Passes.Fan.StructuralGuide.toward
          (point xs i) (point xs ⟨i.val + 1,hn⟩)
      · simp only [hd, ↓reduceIte] at hface
        exact hedge _ (Option.some.inj hface)
      · simp only [hd, ↓reduceIte] at hface
        contradiction
    · simp only [hn, dite_false] at hface
      cases hf : finalPort with
      | none => simp only [hf] at hface; contradiction
      | some dl =>
        obtain ⟨d,l⟩ := dl
        simp only [hf] at hface
        by_cases hd : e = d
        · simp only [hd, ↓reduceIte] at hface
          exact hfinal d l hf hd (Option.some.inj hface)
        · simp only [hd, ↓reduceIte] at hface
          contradiction

theorem serialTile_ne_label (xs : List Pt) (producer : Pt)
    (incoming : Tile.Construction.Passes.Delay.Core.Label)
    (edge : Nat → Tile.Construction.Passes.Delay.Core.Label)
    (finalPort : Option (Direction 3 × Tile.Construction.Passes.Delay.Core.Label))
    (i : Fin xs.length) (g : Tile.Construction.Passes.Delay.Core.Label)
    (hin : incoming ≠ g) (hedge : ∀ k, edge k ≠ g)
    (hfinal : ∀ d l, finalPort = some (d,l) → l ≠ g) :
    ∀ e, serialTile xs producer incoming edge finalPort i e ≠ some g := by
  intro e
  exact serialTile_ne_face xs producer incoming edge finalPort i g e hin hedge
    (fun d l hf _ => hfinal d l hf)

end Tile.Construction.Passes.Delay.StructuralSerialReceivers



end

-- source: Tile.Construction.Passes.Delay.SerialClassifier
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.SerialClassifier

open Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Delay.Core Tile.Construction.Passes.Delay.StructuralRoutePrefix

open Tile.Construction.Passes.Fan.StructuralGuide (toward)

/-- Every present serial face is its incoming label, an indexed internal
output, or the declared final output. This holds even before proving that
input and output directions differ. -/
theorem serialTile_face_cases (xs : List Pt) (producer : Pt)
    (incoming : Label) (edge : Nat → Label)
    (finalPort : Option (Direction 3 × Label))
    (i : Fin xs.length) (e : Direction 3) (g : Label)
    (hf : serialTile xs producer incoming edge finalPort i e = some g) :
    (e = toward (point xs i) (prior xs producer i) ∧
      (if i.val = 0 then incoming else edge (i.val-1)) = g) ∨
    (∃ h : i.val+1 < xs.length,
      e = toward (point xs i) (point xs ⟨i.val+1,h⟩) ∧ edge i.val = g) ∨
    (¬i.val+1 < xs.length ∧ finalPort = some (e,g)) := by
  by_cases he : e = toward (point xs i) (prior xs producer i)
  · left
    refine ⟨he,?_⟩
    simpa only [serialTile,he,↓reduceIte,Option.some.injEq] using hf
  · simp only [serialTile,he,↓reduceIte] at hf
    by_cases hn : i.val+1 < xs.length
    · simp only [hn,dite_true] at hf
      by_cases hd : e = toward (point xs i) (point xs ⟨i.val+1,hn⟩)
      · right; left
        refine ⟨hn,hd,?_⟩
        simpa only [hd,↓reduceIte,Option.some.injEq] using hf
      · simp only [hd,↓reduceIte] at hf
        contradiction
    · simp only [hn,dite_false] at hf
      cases hfinal : finalPort with
      | none => simp only [hfinal] at hf; contradiction
      | some pair =>
        obtain ⟨d,l⟩ := pair
        by_cases hd : e = d
        · right; right
          refine ⟨hn,?_⟩
          have hg : l = g := by simpa only [hfinal,hd,↓reduceIte,Option.some.injEq] using hf
          simpa only [hd,hg] using hfinal
        · simp only [hfinal,hd,↓reduceIte] at hf
          contradiction

/-- The incoming face is always the source incoming label at zero, and
otherwise the immediately preceding indexed edge. -/
theorem serialTile_incoming_face (xs : List Pt) (producer : Pt)
    (incoming : Label) (edge : Nat → Label)
    (finalPort : Option (Direction 3 × Label)) (i : Fin xs.length) :
    serialTile xs producer incoming edge finalPort i
      (toward (point xs i) (prior xs producer i)) =
      some (if i.val = 0 then incoming else edge (i.val-1)) := by
  simp [serialTile]

end Tile.Construction.Passes.Delay.SerialClassifier



end

-- source: Tile.Construction.Passes.Delay.SegmentGeometry
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.SegmentGeometry

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Delay.Control Tile.Construction.Passes.Delay.Core

open Tile.Construction.Passes.Delay.StructuralRouteGeometry

open Tile.Construction.Passes.Delay.StructuralRoutePrefix

open Tile.Construction.Passes.Delay.StructuralRouteContinuation

/-- Every internal edge is a unit lattice move with opposite receiver face. -/
theorem lower_internal_geometry (first : Bool) :
    ∀ i : Fin (lowerPoints 31 0 first).length,
      ∀ h : i.val+1 < (lowerPoints 31 0 first).length,
        nbr (lowerPosition first i) (lowerOutgoing first i) =
          lowerPosition first ⟨i.val+1,h⟩ ∧
        lowerIncoming first ⟨i.val+1,h⟩ = (lowerOutgoing first i).opposite := by
  cases first <;> decide

end Tile.Construction.Passes.Delay.SegmentGeometry



end

-- source: Tile.Construction.Passes.Delay.StationExclusion
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.StationExclusion

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.Core

open Tile.Construction.Passes.Delay.Reader

open Tile.Construction.Passes.Delay.Guide

open Tile.Construction.Passes.Delay.Store

open Tile.Construction.Passes.Delay.Return

open Tile.Construction.Passes.Delay.Station

@[simp] theorem north_ne_forbidden (μ : Mode) (port : NorthPort) (w : ForbiddenLabel) :
    Label.north μ port ≠ forbiddenLabel w := by cases w <;> simp [forbiddenLabel]

@[simp] theorem guide_ne_forbidden (μ : Mode) (p : Parity) (s : DState)
    (port : GuidePort) (w : ForbiddenLabel) :
    Label.guide μ p s port ≠ forbiddenLabel w := by cases w <;> simp [forbiddenLabel]

@[simp] theorem reset_ne_forbidden (μ : Mode) (p : Parity) (k : ResetToken)
    (w : ForbiddenLabel) :
    Label.resetStart μ p k ≠ forbiddenLabel w := by cases w <;> simp [forbiddenLabel]

theorem noForbidden_tile2 (d₁ d₂ : Direction 3) (g₁ g₂ : Tile.Construction.Passes.Delay.Core.Label)
    (h₁ : ∀ w, g₁ ≠ forbiddenLabel w) (h₂ : ∀ w, g₂ ≠ forbiddenLabel w) :
    NoForbidden (tile2 d₁ g₁ d₂ g₂) := by
  intro e w
  simp only [tile2]
  split_ifs <;> simp_all

theorem noForbidden_north_tile2 (d₁ d₂ : Direction 3)
    (g₁ g₂ : NorthPort) (μ : Mode) :
    NoForbidden (tile2 d₁ (.north μ g₁) d₂ (.north μ g₂)) := by
  apply noForbidden_tile2
  · intro w; simp
  · intro w; simp

theorem noForbidden_readerTile (μ : Mode) (p : Parity) (s : DState) (b : Bool)
    (r : Tile.Construction.Passes.Delay.Reader.Role) : NoForbidden (readerTile μ p s b r) := by
  intro e w
  cases r <;> simp [readerTile] <;> try split_ifs <;> simp_all

theorem noForbidden_readerPiece (μ : Mode) (p : Parity) (s : DState) (b : Bool)
    (x : Position 3 × PhysicalTile 3 Tile.Construction.Passes.Delay.Core.Label)
    (hx : x ∈ readerPiece μ p s b) : NoForbidden x.2 := by
  obtain ⟨r, _, hr⟩ := List.mem_map.mp hx
  rw [← hr]
  exact noForbidden_readerTile μ p s b r

theorem noForbidden_guideTile (μ : Mode) (p : Parity) (s : DState)
    (i : Fin 63) : NoForbidden (guideTile μ p s i) := by
  intro e w
  simp only [guideTile]
  split_ifs <;> simp_all

theorem noForbidden_guidePiece (μ : Mode) (p : Parity) (s : DState)
    (x : Position 3 × PhysicalTile 3 Tile.Construction.Passes.Delay.Core.Label)
    (hx : x ∈ guidePiece μ p s) : NoForbidden x.2 := by
  obtain ⟨i, _, hi⟩ := List.mem_map.mp hx
  rw [← hi]
  exact noForbidden_guideTile μ p s i

theorem noForbidden_startTile (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    NoForbidden (startTile μ p s b) := by
  cases p <;> exact noForbidden_north_tile2 _ _ _ _ μ

theorem noForbidden_startSecondTile (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    NoForbidden (startSecondTile μ p s b) := by
  exact noForbidden_north_tile2 _ _ _ _ μ

theorem noForbidden_bridgeStartTile (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    NoForbidden (bridgeStartTile μ p s b) := by
  exact noForbidden_north_tile2 _ _ _ _ μ

theorem noForbidden_northCornerTile (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    NoForbidden (northCornerTile μ p s b) := by
  exact noForbidden_north_tile2 _ _ _ _ μ

theorem noForbidden_northRunTile (μ : Mode) (p : Parity) (s : DState) (b : Bool)
    (i : Fin (northRunCount b (delta s b).1)) :
    NoForbidden (northRunTile μ p s b i) := by
  exact noForbidden_north_tile2 _ _ _ _ μ

theorem noForbidden_evenTerminal (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    ∀ x ∈ evenTerminal μ p s b, NoForbidden x.2 := by
  intro x hx
  simp only [evenTerminal, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl
  all_goals exact noForbidden_north_tile2 _ _ _ _ μ

theorem noForbidden_oddTerminal (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    ∀ x ∈ oddTerminal μ p s b, NoForbidden x.2 := by
  intro x hx
  simp only [oddTerminal, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals exact noForbidden_north_tile2 _ _ _ _ μ

theorem noForbidden_rawStorePiece (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    ∀ x ∈ rawStorePiece μ p s b, NoForbidden x.2 := by
  cases p
  · simp [rawStorePiece, noForbidden_startTile, noForbidden_bridgeStartTile,
      noForbidden_northCornerTile]
    intro a t h
    rcases h with ⟨i, _, rfl⟩ | h
    · exact noForbidden_northRunTile μ .even s b i
    · exact noForbidden_evenTerminal μ .even s b (a, t) h
  · simp [rawStorePiece, noForbidden_startTile, noForbidden_startSecondTile,
      noForbidden_bridgeStartTile, noForbidden_northCornerTile]
    intro a t h
    rcases h with ⟨i, _, rfl⟩ | h
    · exact noForbidden_northRunTile μ .odd s b i
    · exact noForbidden_oddTerminal μ .odd s b (a, t) h

theorem noForbidden_changedStoreTile (μ : Mode) (p : Parity) (s : DState)
    (b : Bool) (q : Position 3) (t : PhysicalTile 3 Tile.Construction.Passes.Delay.Core.Label)
    (ht : NoForbidden t) :
    NoForbidden (changedStoreTile μ p s b q t) := by
  intro e w
  simp only [changedStoreTile]
  split_ifs <;> try simp
  exact ht e w

theorem noForbidden_nativeStorePiece (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    ∀ x ∈ nativeStorePiece μ p s b, NoForbidden x.2 := by
  intro x hx
  simp only [nativeStorePiece] at hx
  obtain ⟨⟨q,t⟩,hraw,hpart⟩ := List.mem_flatMap.mp hx
  have ht : NoForbidden t := noForbidden_rawStorePiece μ p s b (q,t) hraw
  by_cases hbridge : q = pos (storeX p) (sourceStoreY (delta s b).1) 2
  · simp only [hbridge, ↓reduceIte, List.mem_cons, List.not_mem_nil,
      or_false] at hpart
    rcases hpart with rfl | rfl
    · exact noForbidden_north_tile2 _ _ _ _ μ
    · simpa only [hbridge] using noForbidden_changedStoreTile μ p s b q t ht
  · simp only [hbridge, ↓reduceIte, List.mem_cons, List.not_mem_nil,
      or_false] at hpart
    rcases hpart with rfl
    exact noForbidden_changedStoreTile μ p s b q t ht

theorem noForbidden_returnTile (μ : Mode) (p : Parity) (s : DState)
    (b : Bool) (i : Fin (returnPoints p (delta s b).1).length) :
    NoForbidden (returnTile μ p s b i) := by
  intro e w
  simp only [returnTile]
  split_ifs <;> simp

theorem noForbidden_changedReturnTile (μ : Mode) (p : Parity) (s : DState)
    (b : Bool) (i : Fin (returnPoints p (delta s b).1).length) :
    NoForbidden (changedReturnTile μ p s b i) := by
  intro e w
  simp only [changedReturnTile]
  split_ifs <;> try simp
  exact noForbidden_returnTile μ p s b i e w

theorem noForbidden_changedLoTile (μ : Mode) (p : Parity) (s : DState)
    (b : Bool) (q : Position 3) (t : PhysicalTile 3 Tile.Construction.Passes.Delay.Core.Label)
    (ht : NoForbidden t) : NoForbidden (changedLoTile μ p s b q t) := by
  intro e w
  simp only [changedLoTile]
  split_ifs <;> try simp
  exact ht e w

theorem noForbidden_evenLoTail (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    ∀ x ∈ evenLoTail μ p s b, NoForbidden x.2 := by
  intro x hx
  simp only [evenLoTail, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl
  all_goals exact noForbidden_north_tile2 _ _ _ _ μ

theorem noForbidden_oddLoTail (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    ∀ x ∈ oddLoTail μ p s b, NoForbidden x.2 := by
  intro x hx
  simp only [oddLoTail, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl
  exact noForbidden_north_tile2 _ _ _ _ μ

theorem noForbidden_nativeReturnPath (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    ∀ x ∈ nativeReturnPath μ p s b, NoForbidden x.2 := by
  intro x hx
  simp only [nativeReturnPath] at hx
  obtain ⟨i, _, hpart⟩ := List.mem_flatMap.mp hx
  by_cases hcross : crossesDown p (delta s b).1 i = true
  · simp only [hcross, ↓reduceIte, List.mem_cons, List.not_mem_nil,
      or_false] at hpart
    rcases hpart with rfl | rfl
    · exact noForbidden_changedReturnTile μ p s b i
    · exact noForbidden_north_tile2 _ _ _ _ μ
  · simp [hcross] at hpart
    rcases hpart with rfl
    exact noForbidden_changedReturnTile μ p s b i

theorem noForbidden_nativeReturnPiece (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    ∀ x ∈ nativeReturnPiece μ p s b, NoForbidden x.2 := by
  intro x hx
  simp only [nativeReturnPiece, List.mem_append] at hx
  rcases hx with hpath | htail
  · exact noForbidden_nativeReturnPath μ p s b x hpath
  · obtain ⟨⟨q,t⟩,hraw,rfl⟩ := List.mem_map.mp htail
    have ht : NoForbidden t := by
      cases p
      · exact noForbidden_evenLoTail μ .even s b (q,t) (by simpa using hraw)
      · exact noForbidden_oddLoTail μ .odd s b (q,t) (by simpa using hraw)
    exact noForbidden_changedLoTile μ p s b q t ht

theorem noForbidden_forkTile (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    NoForbidden (forkTile μ p s b) := by
  intro e w
  simp only [forkTile]
  split_ifs <;> simp_all

theorem noForbidden_nativeStationPiece (μ : Mode) (p : Parity) (s : DState)
    (b : Bool) (x : Position 3 × PhysicalTile 3 Tile.Construction.Passes.Delay.Core.Label)
    (hx : x ∈ nativeStationPiece μ p s b) : NoForbidden x.2 := by
  unfold nativeStationPiece at hx
  rcases List.mem_append.mp hx with hfront | hreturn
  · rcases List.mem_append.mp hfront with hreader | hstore
    · exact noForbidden_readerPiece μ p s b x hreader
    · exact noForbidden_nativeStorePiece μ p s b x hstore
  · exact noForbidden_nativeReturnPiece μ p s b x hreturn

theorem noForbidden_stationPiece (μ : Mode) (p : Parity) (s : DState)
    (b : Bool) (x : Position 3 × PhysicalTile 3 Tile.Construction.Passes.Delay.Core.Label)
    (hx : x ∈ stationPiece μ p s b) : NoForbidden x.2 := by
  unfold stationPiece at hx
  rcases List.mem_append.mp hx with hfront | hfork
  · rcases List.mem_append.mp hfront with hnative | hguide
    · exact noForbidden_nativeStationPiece μ p s b x hnative
    · exact noForbidden_guidePiece μ p (delta s b).2 x hguide
  · simp only [List.mem_singleton] at hfork
    subst x
    exact noForbidden_forkTile μ p s b

theorem stationFamily_noForbidden (e : Direction 3)
    (w : ForbiddenLabel)
    (t : PhysicalTile 3 Tile.Construction.Passes.Delay.Core.Label)
    (ht : t ∈ stationFamily.stock) : t e ≠ some (forbiddenLabel w) := by
  obtain ⟨μ,p,s,b,q,hmem⟩ := (mem_stationFamily_stock_iff t).mp ht
  exact noForbidden_stationPiece μ p s b (q,t) hmem e w

end Tile.Construction.Passes.Delay.StationExclusion



end

-- source: Tile.Construction.Family.F0DelayTagged
section

set_option autoImplicit false

namespace Tile.Construction.Family.F0DelayTagged

open Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Delay.Core

open Tile.Construction.Passes.Delay.Control

theorem stock_dlyTagged_image :
    dlyTagged.stock =
      Tile.Construction.Passes.Delay.Inventory.delayFamily.stock.image
        (Tile.ATAM.GlueLift.liftTile taggedSpell) := by
  exact Tile.Construction.Family.Family.stock_lift taggedSpell _

theorem mem_dlyTagged_iff (t : PhysicalTile 3 FGlue) :
    t ∈ dlyTagged.stock ↔
      ∃ s ∈ Tile.Construction.Passes.Delay.Inventory.delayFamily.stock,
        Tile.ATAM.GlueLift.liftTile taggedSpell s = t := by
  rw [stock_dlyTagged_image]
  exact Finset.mem_image

end Tile.Construction.Family.F0DelayTagged



end

-- source: Tile.Construction.Passes.Delay.SpellingFields
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.SpellingFields

/-- Decimal rendering followed by a nondigit delimiter preserves both the
numeric field and its suffix, with no bound or finite check on the number. -/
theorem nat_field_inj (sep : Char) (hsep : sep.isDigit = false)
    (m n : Nat) (s t : String)
    (h : toString m ++ String.singleton sep ++ s =
      toString n ++ String.singleton sep ++ t) : m = n ∧ s = t := by
  obtain ⟨hnum,htail⟩ := string_separator_inj sep _ _ _ _
    (nat_separator_absent m sep hsep) (nat_separator_absent n sep hsep) h
  exact ⟨Nat.repr_injective hnum, htail⟩

/-- Fixed-width prefix fields can be recovered without any delimiter. -/
theorem string_fixed_prefix_inj (a b c d : String)
    (hlen : a.toList.length = c.toList.length) (h : a ++ b = c ++ d) :
    a = c ∧ b = d := by
  have ht := congrArg String.toList h
  simp only [String.toList_append] at ht
  obtain ⟨hl,hr⟩ := List.append_inj ht hlen
  exact ⟨String.toList_injective hl, String.toList_injective hr⟩

/-- Fixed-width suffix fields, including mode suffixes, are equally recoverable. -/
theorem string_fixed_suffix_inj (a b c d : String)
    (hlen : b.toList.length = d.toList.length) (h : a ++ b = c ++ d) :
    a = c ∧ b = d := by
  have ht := congrArg String.toList h
  simp only [String.toList_append] at ht
  obtain ⟨hl,hr⟩ := List.append_inj' ht hlen
  exact ⟨String.toList_injective hl, String.toList_injective hr⟩

/-- A decimal prefix cannot begin with a nondigit constructor tag. -/
theorem nat_start_ne (n : Nat) (s t : String) (c : Char)
    (hc : c.isDigit = false) :
    toString n ++ s ≠ String.singleton c ++ t := by
  intro h
  have hp := congrArg (fun x : String => x.toList.takeWhile Char.isDigit) h
  have hd : ∀ d ∈ (toString n).toList, d.isDigit := by
    intro d hh
    exact Nat.isDigit_of_mem_toDigits (b := 10) (by omega) (by omega) (by simpa using hh)
  simp only [String.toList_append, String.toList_singleton,
    List.takeWhile_append_of_pos hd, List.singleton_append, List.takeWhile_cons,
    hc, Bool.false_eq_true, ↓reduceIte] at hp
  have he : (toString n).toList = [] := (List.append_eq_nil_iff.mp hp).1
  have hn : (toString n).toList ≠ [] := by simp
  exact hn he

end Tile.Construction.Passes.Delay.SpellingFields



end

-- source: Tile.Construction.Passes.Delay.Receivers
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.StructuralWestExclusion

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.Core

open Tile.Construction.Passes.Delay.Reader

open Tile.Construction.Passes.Delay.Guide

open Tile.Construction.Passes.Delay.Store

open Tile.Construction.Passes.Delay.Return

open Tile.Construction.Passes.Delay.Station

theorem stationFamily_noWest (e : Direction 3)
    (w : Tile.Construction.Passes.Delay.West.WestLabel)
    (t : PhysicalTile 3 Tile.Construction.Passes.Delay.Core.Label)
    (ht : t ∈ stationFamily.stock) : t e ≠ some (.west w) := by
  exact Tile.Construction.Passes.Delay.StationExclusion.stationFamily_noForbidden e (.west w) t ht

/-- Route labels occur only in reset-route tiles, never in a station tile. -/
theorem stationFamily_noRoute (e : Direction 3) (μ : Mode) (p : Parity)
    (k : DKey) (port : RoutePort) (t : PhysicalTile 3 Tile.Construction.Passes.Delay.Core.Label)
    (ht : t ∈ stationFamily.stock) : t e ≠ some (.route μ p k port) := by
  exact Tile.Construction.Passes.Delay.StationExclusion.stationFamily_noForbidden e
      (.route μ p k port) t ht

end Tile.Construction.Passes.Delay.StructuralWestExclusion

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.StructuralWestJoint

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.ATAM

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.Core

open Tile.Construction.Passes.Delay.West

open Tile.Construction.Passes.Delay.WestReceivers

open Tile.Construction.Passes.Delay.StructuralRouteGeometry

open Tile.Construction.Passes.Delay.StructuralRoutePrefix

open Tile.Construction.Passes.Delay.StructuralRouteContinuation

open Tile.Construction.Passes.Delay.StructuralRouteRoles

open Tile.Construction.Passes.Delay.StructuralSerialReceivers

open Tile.Construction.Passes.Delay.Station

open Tile.Construction.Passes.Delay.StructuralWestExclusion

open Tile.Construction.Passes.Delay.Inventory

theorem incoming_ne_arrive (i : Fin 30) : incoming i ≠ .arrive := by
  intro h
  have hc : i.val = 30 := by
    calc
      i.val = incomingCode (incoming i) := (incomingCode_incoming i).symm
      _ = incomingCode .arrive := congrArg incomingCode h
      _ = 30 := rfl
  exact (Nat.ne_of_lt i.isLt) hc

theorem role_receiver_west_or_middle (μ μ' : Mode) (p p' : Parity)
    (k k' : DKey) (port : WestPort) (r : Role k')
    (hface : roleTile μ' p' k' r xp =
      some (.west (label μ p k port))) :
    (∃ (h : continuing k' = true) (j : Fin 30), r = .west h j) ∨
      (∃ h : continuing k' = true, r = .middleFork h) := by
  cases r with
  | west h j => exact Or.inl ⟨h,j,rfl⟩
  | «prefix» j =>
      have h := serialTile_ne_face (prefixPoints 31 0 k') (31,1,0)
        (.resetStart μ' p' (.live k')) (prefixEdge μ' p' k')
        (prefixFinal μ' p' k') j
        (.west (label μ p k port)) xp
        (by simp) (by intro n; cases k' <;> simp [prefixEdge])
        (by
          intro d l hf hd
          cases k' with
          | idle phase =>
              simp [prefixFinal] at hf
              cases hf
              subst l
              simp
          | deposit phase bit first final =>
              cases final <;> simp [prefixFinal] at hf <;>
                cases hf <;> subst l <;> simp
          | dormant => simp [prefixFinal] at hf)
      exact False.elim (h hface)
  | tailFork h => simp [roleTile, tailForkTile, xp, xm, zm, zp] at hface
  | lowerFirst h j =>
      have hn := serialTile_ne_face (lowerPoints 31 0 true) (31,8,5)
        (.route μ' p' k' (.lowerStart true))
        (fun n => .route μ' p' k' (.lowerEdge true n))
        (some (xm, .west (label μ' p' k' .entrance))) j
        (.west (label μ p k port)) xp
        (by simp) (by intro n; simp)
        (by intro d l hf hd; cases hf; exact False.elim (by simpa [xp,xm] using hd))
      exact False.elim (hn hface)
  | lowerMiddle h j =>
      have hn := serialTile_ne_face (lowerPoints 31 0 false) (31,8,5)
        (.route μ' p' k' (.lowerStart false))
        (fun n => .route μ' p' k' (.lowerEdge false n))
        (some (xm, .west (label μ' p' k' .entrance))) j
        (.west (label μ p k port)) xp
        (by simp) (by intro n; simp)
        (by intro d l hf hd; cases hf; exact False.elim (by simpa [xp,xm] using hd))
      exact False.elim (hn hface)
  | middleFork h => exact Or.inr ⟨h,rfl⟩
  | head h j =>
      have hn := serialTile_ne_face (headPoints (-1) 0) (-1,8,5)
        (.route μ' p' k' .upperStart)
        (fun n => .route μ' p' k' (.headEdge n))
        (some (zp, nextLaunch μ' p' k')) j
        (.west (label μ p k port)) xp
        (by simp) (by intro n; simp)
        (by intro d l hf hd; cases hf; exact False.elim (by simpa [xp,zp] using hd))
      exact False.elim (hn hface)

theorem role_receiver_west (μ μ' : Mode) (p p' : Parity)
    (k k' : DKey) (i : Fin 30) (r : Role k')
    (hface : roleTile μ' p' k' r xp =
      some (.west (label μ p k (incoming i)))) :
    ∃ (h : continuing k' = true) (j : Fin 30), r = .west h j := by
  obtain hwest | ⟨h,hr⟩ := role_receiver_west_or_middle μ μ' p p' k k' (incoming i) r hface
  · exact hwest
  · subst r
    simp [roleTile,middleForkTile,xp,xm,zm,zp] at hface
    have hp : incoming i = .arrive := (congrArg WestLabel.port hface).symm
    exact False.elim (incoming_ne_arrive i hp)

theorem routeFamily_west_fibre (μ : Mode) (p : Parity) (s : DState)
    (i : Fin 30) (hs : continuing (keyOf s) = true) :
    routeFamily.fibre xp
        (some (.west (label μ p (keyOf s) (incoming i)))) =
      {Tile.Construction.Passes.Delay.StructuralRouteContinuation.westTile μ p (keyOf s) i} := by
  ext t
  rw [Tile.Construction.Family.Family.mem_fibre]
  constructor
  · rintro ⟨ht,hface⟩
    obtain ⟨⟨⟨μ',p',s'⟩,r⟩,hr⟩ := Tile.Construction.Family.Family.mem_stock.mp ht
    change roleTile μ' p' (keyOf s'.val) r = t at hr
    rw [← hr] at hface ⊢
    obtain ⟨h,j,hrole⟩ := role_receiver_west μ μ' p p'
      (keyOf s) (keyOf s'.val) i r hface
    subst r
    have hwest : label μ' p' (keyOf s'.val) (incoming j) =
        label μ p (keyOf s) (incoming i) := by
      simpa only [roleTile, Tile.Construction.Passes.Delay.StructuralRouteContinuation.westTile,
        (west_faces μ' p' (keyOf s'.val) j).1, Option.map_some,
        Option.some.injEq, Tile.Construction.Passes.Delay.Core.Label.west.injEq] using hface
    have hμ : μ' = μ := congrArg WestLabel.mode hwest
    have hp : p' = p := congrArg WestLabel.parity hwest
    have hk : keyOf s'.val = keyOf s := congrArg WestLabel.key hwest
    have hj : j = i := incoming_injective (congrArg WestLabel.port hwest)
    subst μ'; subst p'; subst j
    change Tile.Construction.Passes.Delay.StructuralRouteContinuation.westTile μ p (keyOf s'.val)
        i ∈
      {Tile.Construction.Passes.Delay.StructuralRouteContinuation.westTile μ p (keyOf s) i}
    simp [hk]
  · intro ht
    have ht' : t = Tile.Construction.Passes.Delay.StructuralRouteContinuation.westTile μ p (keyOf s)
        i := by
      simpa using ht
    subst t
    have hlive : (keyOf s).live = true := by
      cases hk : keyOf s <;> simp_all [continuing, DKey.live]
    exact ⟨Tile.Construction.Family.Family.gen_mem_stock routeFamily
      (⟨(μ,p,⟨s,hlive⟩),.west hs i⟩),
      by simp only [roleTile, Tile.Construction.Passes.Delay.StructuralRouteContinuation.westTile,
        (west_faces μ p (keyOf s) i).1, Option.map_some]⟩

theorem delayFamily_west_fibre (μ : Mode) (p : Parity) (s : DState)
    (i : Fin 30) (hs : continuing (keyOf s) = true) :
    delayFamily.fibre xp
        (some (.west (label μ p (keyOf s) (incoming i)))) =
      {Tile.Construction.Passes.Delay.StructuralRouteContinuation.westTile μ p (keyOf s) i} := by
  have hstation : stationFamily.fibre xp
      (some (.west (label μ p (keyOf s) (incoming i)))) = ∅ := by
    ext t
    simp only [Finset.notMem_empty, iff_false]
    intro ht
    obtain ⟨hstock,hface⟩ := Tile.Construction.Family.Family.mem_fibre.mp ht
    exact stationFamily_noWest xp (label μ p (keyOf s) (incoming i)) t hstock hface
  rw [delayFamily_fibre_union, hstation,
    routeFamily_west_fibre μ p s i hs]
  simp

end Tile.Construction.Passes.Delay.StructuralWestJoint



end

-- source: Tile.Construction.Passes.Delay.ReaderReceivers
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.ReaderReceivers

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.Core

open Tile.Construction.Passes.Delay.Reader

open Tile.Construction.Passes.Delay.Guide

open Tile.Construction.Passes.Delay.Store

open Tile.Construction.Passes.Delay.Return

open Tile.Construction.Passes.Delay.Station

theorem readerLabel_ne (l g : Tile.Construction.Passes.Delay.Core.Label)
    (hl : isReaderLabel l = false) (hg : isReaderLabel g = true) : l ≠ g := by
  intro he
  rw [← he, hl] at hg
  contradiction

theorem readerLabel_false {l g : Tile.Construction.Passes.Delay.Core.Label}
    (he : some l = some g) (hl : isReaderLabel l = false)
    (hg : isReaderLabel g = true) : False :=
  readerLabel_ne l g hl hg (Option.some.inj he)

theorem noReader_tile2 (d₁ d₂ : Direction 3)
    (g₁ g₂ : Tile.Construction.Passes.Delay.Core.Label)
    (h₁ : isReaderLabel g₁ = false) (h₂ : isReaderLabel g₂ = false) :
    NoReader (tile2 d₁ g₁ d₂ g₂) := by
  intro e g hg he
  simp only [tile2] at he
  split_ifs at he <;> simp_all

theorem noReader_guideTile (μ : Mode) (p : Parity) (s : DState)
    (i : Fin 63) : NoReader (guideTile μ p s i) := by
  intro e g hg
  intro he
  simp only [guideTile] at he
  split_ifs at he <;> first
    | exact readerLabel_false he rfl hg
    | contradiction

theorem noReader_guidePiece (μ : Mode) (p : Parity) (s : DState)
    (x : Position 3 × PhysicalTile 3 Tile.Construction.Passes.Delay.Core.Label)
    (hx : x ∈ guidePiece μ p s) : NoReader x.2 := by
  obtain ⟨i, _, hi⟩ := List.mem_map.mp hx
  rw [← hi]
  exact noReader_guideTile μ p s i

theorem noReader_startTile (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    NoReader (startTile μ p s b) := by
  cases p <;> unfold startTile <;> apply noReader_tile2 <;> simp [isReaderLabel]

theorem noReader_startSecondTile (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    NoReader (startSecondTile μ p s b) := by
  unfold startSecondTile
  apply noReader_tile2 <;> simp [isReaderLabel]

theorem noReader_bridgeStartTile (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    NoReader (bridgeStartTile μ p s b) := by
  unfold bridgeStartTile
  apply noReader_tile2 <;> simp [isReaderLabel]

theorem noReader_northCornerTile (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    NoReader (northCornerTile μ p s b) := by
  unfold northCornerTile
  apply noReader_tile2 <;> simp [isReaderLabel]

theorem noReader_northRunTile (μ : Mode) (p : Parity) (s : DState) (b : Bool)
    (i : Fin (northRunCount b (delta s b).1)) :
    NoReader (northRunTile μ p s b i) := by
  unfold northRunTile
  apply noReader_tile2 <;> simp [isReaderLabel]

theorem noReader_evenTerminal (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    ∀ x ∈ evenTerminal μ p s b, NoReader x.2 := by
  intro x hx
  simp only [evenTerminal, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl
  all_goals apply noReader_tile2 <;> simp [isReaderLabel]

theorem noReader_oddTerminal (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    ∀ x ∈ oddTerminal μ p s b, NoReader x.2 := by
  intro x hx
  simp only [oddTerminal, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals apply noReader_tile2 <;> simp [isReaderLabel]

theorem noReader_rawStorePiece (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    ∀ x ∈ rawStorePiece μ p s b, NoReader x.2 := by
  cases p
  · simp [rawStorePiece, noReader_startTile, noReader_bridgeStartTile,
      noReader_northCornerTile]
    intro a t h
    rcases h with ⟨i, _, rfl⟩ | h
    · exact noReader_northRunTile μ .even s b i
    · exact noReader_evenTerminal μ .even s b (a, t) h
  · simp [rawStorePiece, noReader_startTile, noReader_startSecondTile,
      noReader_bridgeStartTile, noReader_northCornerTile]
    intro a t h
    rcases h with ⟨i, _, rfl⟩ | h
    · exact noReader_northRunTile μ .odd s b i
    · exact noReader_oddTerminal μ .odd s b (a, t) h

theorem noReader_changedStoreTile (μ : Mode) (p : Parity) (s : DState)
    (b : Bool) (q : Position 3) (t : PhysicalTile 3 Tile.Construction.Passes.Delay.Core.Label)
    (ht : NoReader t) :
    NoReader (changedStoreTile μ p s b q t) := by
  intro e g hg
  intro he
  simp only [changedStoreTile] at he
  split_ifs at he <;> try { exact readerLabel_false he rfl hg } <;> try contradiction
  exact ht e g hg he

theorem noReader_nativeStorePiece (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    ∀ x ∈ nativeStorePiece μ p s b, NoReader x.2 := by
  intro x hx
  simp only [nativeStorePiece] at hx
  obtain ⟨⟨q,t⟩,hraw,hpart⟩ := List.mem_flatMap.mp hx
  have ht : NoReader t := noReader_rawStorePiece μ p s b (q,t) hraw
  by_cases hbridge : q = pos (storeX p) (sourceStoreY (delta s b).1) 2
  · simp only [hbridge, ↓reduceIte, List.mem_cons, List.not_mem_nil,
      or_false] at hpart
    rcases hpart with rfl | rfl
    · apply noReader_tile2 <;> simp [isReaderLabel]
    · simpa only [hbridge] using noReader_changedStoreTile μ p s b q t ht
  · simp only [hbridge, ↓reduceIte, List.mem_cons, List.not_mem_nil,
      or_false] at hpart
    rcases hpart with rfl
    exact noReader_changedStoreTile μ p s b q t ht

theorem noReader_returnTile (μ : Mode) (p : Parity) (s : DState)
    (b : Bool) (i : Fin (returnPoints p (delta s b).1).length) :
    NoReader (returnTile μ p s b i) := by
  intro e g hg
  intro he
  simp only [returnTile] at he
  split_ifs at he <;> first
    | exact readerLabel_false he rfl hg
    | contradiction

theorem noReader_changedReturnTile (μ : Mode) (p : Parity) (s : DState)
    (b : Bool) (i : Fin (returnPoints p (delta s b).1).length) :
    NoReader (changedReturnTile μ p s b i) := by
  intro e g hg
  intro he
  simp only [changedReturnTile] at he
  split_ifs at he <;> try { exact readerLabel_false he rfl hg } <;> try contradiction
  exact noReader_returnTile μ p s b i e g hg he

theorem noReader_changedLoTile (μ : Mode) (p : Parity) (s : DState)
    (b : Bool) (q : Position 3) (t : PhysicalTile 3 Tile.Construction.Passes.Delay.Core.Label)
    (ht : NoReader t) : NoReader (changedLoTile μ p s b q t) := by
  intro e g hg
  intro he
  simp only [changedLoTile] at he
  split_ifs at he <;> try { exact readerLabel_false he rfl hg } <;> try contradiction
  exact ht e g hg he

theorem noReader_evenLoTail (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    ∀ x ∈ evenLoTail μ p s b, NoReader x.2 := by
  intro x hx
  simp only [evenLoTail, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl
  all_goals apply noReader_tile2 <;> simp [isReaderLabel]

theorem noReader_oddLoTail (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    ∀ x ∈ oddLoTail μ p s b, NoReader x.2 := by
  intro x hx
  simp only [oddLoTail, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl
  apply noReader_tile2 <;> simp [isReaderLabel]

theorem noReader_nativeReturnPath (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    ∀ x ∈ nativeReturnPath μ p s b, NoReader x.2 := by
  intro x hx
  simp only [nativeReturnPath] at hx
  obtain ⟨i, _, hpart⟩ := List.mem_flatMap.mp hx
  by_cases hcross : crossesDown p (delta s b).1 i = true
  · simp only [hcross, ↓reduceIte, List.mem_cons, List.not_mem_nil,
      or_false] at hpart
    rcases hpart with rfl | rfl
    · exact noReader_changedReturnTile μ p s b i
    · apply noReader_tile2 <;> simp [isReaderLabel]
  · simp [hcross] at hpart
    rcases hpart with rfl
    exact noReader_changedReturnTile μ p s b i

theorem noReader_nativeReturnPiece (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    ∀ x ∈ nativeReturnPiece μ p s b, NoReader x.2 := by
  intro x hx
  simp only [nativeReturnPiece, List.mem_append] at hx
  rcases hx with hpath | htail
  · exact noReader_nativeReturnPath μ p s b x hpath
  · obtain ⟨⟨q,t⟩,hraw,rfl⟩ := List.mem_map.mp htail
    have ht : NoReader t := by
      cases p
      · exact noReader_evenLoTail μ .even s b (q,t) (by simpa using hraw)
      · exact noReader_oddLoTail μ .odd s b (q,t) (by simpa using hraw)
    exact noReader_changedLoTile μ p s b q t ht

theorem noReader_forkTile (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    NoReader (forkTile μ p s b) := by
  intro e g hg
  intro he
  simp only [forkTile] at he
  split_ifs at he <;> first
    | exact readerLabel_false he rfl hg
    | contradiction

open Tile.Construction.Passes.Delay.StructuralRouteGeometry

open Tile.Construction.Passes.Delay.StructuralRoutePrefix

open Tile.Construction.Passes.Delay.StructuralRouteContinuation

open Tile.Construction.Passes.Delay.StructuralRouteRoles

open Tile.Construction.Passes.Delay.StructuralSerialReceivers

open Tile.Construction.Passes.Delay.Inventory

/-- Keyed route source roles have no reader-internal label. -/
theorem noReader_roleTile (μ : Mode) (p : Parity) (k : DKey)
    (r : Tile.Construction.Passes.Delay.StructuralRouteRoles.Role k) :
        NoReader (roleTile μ p k r) := by
  intro e g hg
  have exclude : ∀ l, isReaderLabel l = false → l ≠ g := by
    intro l hl he
    subst g
    simp_all
  cases r with
  | «prefix» i =>
    apply serialTile_ne_face
    · exact exclude _ rfl
    · intro n; apply exclude; cases k <;> rfl
    · intro d l hf hd
      cases k with
      | idle phase => simp [prefixFinal] at hf; obtain ⟨rfl, rfl⟩ := hf; exact exclude _ rfl
      | deposit phase bit first final =>
        cases final <;> simp [prefixFinal] at hf <;> obtain ⟨rfl, rfl⟩ := hf <;> exact exclude _ rfl
      | dormant => simp [prefixFinal] at hf
  | tailFork h =>
    intro he
    simp only [roleTile, tailForkTile] at he
    split_ifs at he <;> first
    | exact readerLabel_false he rfl hg
    | contradiction
  | middleFork h =>
    intro he
    simp only [roleTile, middleForkTile] at he
    split_ifs at he <;> first
    | exact readerLabel_false he rfl hg
    | contradiction
  | lowerFirst h i =>
    exact serialTile_ne_face (lowerPoints 31 0 true) (31,8,5)
      (.route μ p k (.lowerStart true)) (fun n => .route μ p k (.lowerEdge true n))
      (some (xm, .west ⟨μ,p,k,.entrance⟩)) i g e
      (exclude _ rfl) (fun _ => exclude _ rfl)
      (by intro d l hf hd; cases hf; exact exclude _ rfl)
  | lowerMiddle h i =>
    exact serialTile_ne_face (lowerPoints 31 0 false) (31,8,5)
      (.route μ p k (.lowerStart false)) (fun n => .route μ p k (.lowerEdge false n))
      (some (xm, .west ⟨μ,p,k,.entrance⟩)) i g e
      (exclude _ rfl) (fun _ => exclude _ rfl)
      (by intro d l hf hd; cases hf; exact exclude _ rfl)
  | west h i =>
    intro he
    simp only [roleTile, Tile.Construction.Passes.Delay.StructuralRouteContinuation.westTile] at he
    cases hw : Tile.Construction.Passes.Delay.West.westTile μ p k i e with
    | none => simp [hw] at he
    | some w =>
      simp only [hw, Option.map_some] at he
      exact readerLabel_false he rfl hg
  | head h i =>
    apply serialTile_ne_face (headPoints (-1) 0) (-1,8,5)
      (.route μ p k .upperStart) (fun n => .route μ p k (.headEdge n))
      (some (zp, nextLaunch μ p k)) i g e
    · exact exclude _ rfl
    · intro n; exact exclude _ rfl
    · intro d l hf hd
      cases hf
      exact exclude _ rfl

/-- Any reader-role classifier lifts to the complete typed DELAY inventory:
every other source piece excludes all reader-internal labels. -/
theorem delayFamily_reader_fibre (μ : Mode) (p : Parity) (s : DState)
    (b : Bool) (r : Tile.Construction.Passes.Delay.Reader.Role)
    (e : Direction 3) (g : Tile.Construction.Passes.Delay.Core.Label)
    (hg : isReaderLabel g = true)
    (hface : readerTile μ p s b r e = some g)
    (hunique : ∀ μ' p' s' b' r', readerTile μ' p' s' b' r' e = some g →
      readerTile μ' p' s' b' r' = readerTile μ p s b r) :
    delayFamily.fibre e (some g) = {readerTile μ p s b r} := by
  ext t
  rw [Tile.Construction.Family.Family.mem_fibre]
  constructor
  · rintro ⟨ht, hf⟩
    rcases (mem_delayFamily_stock_iff t).mp ht with hs | hr
    · obtain ⟨μ',p',s',b',q,hq⟩ := (mem_stationFamily_stock_iff t).mp hs
      simp only [stationPiece, nativeStationPiece, List.mem_append,
        List.mem_singleton] at hq
      rcases hq with (((hr | hs) | ht) | hg') | hfork
      · obtain ⟨r', _, heq⟩ := List.mem_map.mp hr
        have heqt := congrArg Prod.snd heq
        change readerTile μ' p' s' b' r' = t at heqt
        subst t
        exact Finset.mem_singleton.mpr (hunique μ' p' s' b' r' hf)
      · exact False.elim (noReader_nativeStorePiece μ' p' s' b' (q,t) hs e g hg hf)
      · exact False.elim (noReader_nativeReturnPiece μ' p' s' b' (q,t) ht e g hg hf)
      · exact False.elim (noReader_guidePiece μ' p' (delta s' b').2 (q,t) hg' e g hg hf)
      · have heqt := congrArg Prod.snd hfork
        change t = forkTile μ' p' s' b' at heqt
        subst t
        exact False.elim (noReader_forkTile μ' p' s' b' e g hg hf)
    · obtain ⟨⟨⟨μ',p',s'⟩,r'⟩,hr⟩ := Tile.Construction.Family.Family.mem_stock.mp hr
      change roleTile μ' p' (keyOf s'.val) r' = t at hr
      subst t
      exact False.elim (noReader_roleTile μ' p' (keyOf s'.val) r' e g hg hf)
  · intro ht
    have ht' := Finset.mem_singleton.mp ht
    subst t
    refine ⟨(mem_delayFamily_stock_iff _).mpr (Or.inl ?_), hface⟩
    apply (mem_stationFamily_stock_iff _).mpr
    refine ⟨μ,p,s,b,readerPos b r,?_⟩
    have hr : (readerPos b r, readerTile μ p s b r) ∈ readerPiece μ p s b := by
      cases r <;> simp [readerPiece]
    exact List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_left _ (List.mem_append_left _ hr)))

/-- Complete typed DELAY receiver fibre for the source `branch` reader role. -/
theorem delayFamily_reader_branch_fibre (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    delayFamily.fibre (if b then ym else yp) (some (.north μ (.branch p s b))) =
      {readerTile μ p s b .branch} := by
  apply delayFamily_reader_fibre μ p s b .branch (if b then ym else yp) (.north μ (.branch p s b))
      rfl
  · cases b <;> rfl
  · intro μ' p' s' b' r' h
    cases b <;> cases b' <;> cases r' <;>
      simp [readerTile, xm, xp, ym, yp, zm, zp] at h ⊢
    all_goals obtain ⟨rfl, rfl, rfl⟩ := h; rfl

end Tile.Construction.Passes.Delay.ReaderReceivers



end

-- source: Tile.Construction.Passes.Delay.SegmentReceivers
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.SegmentReceivers

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.Control Tile.Construction.Passes.Delay.Core

open Tile.Construction.Passes.Delay.StructuralRouteGeometry

open Tile.Construction.Passes.Delay.StructuralRoutePrefix

open Tile.Construction.Passes.Delay.StructuralRouteContinuation

open Tile.Construction.Passes.Delay.SerialClassifier

open Tile.Construction.Passes.Delay.SegmentGeometry

/-- An indexed lower label occurs only as the preceding input or current
output of the same keyed lower path. The statement covers both lower shapes. -/
theorem lowerEdge_face_source (μ μ' : Mode) (p p' : Parity) (k k' : DKey)
    (first first' : Bool) (i : Nat)
    (j : Fin (lowerPoints 31 0 first').length) (e : Direction 3)
    (hf : lowerTile μ' p' k' first' 31 0 j e =
      some (.route μ p k (.lowerEdge first i))) :
    μ' = μ ∧ p' = p ∧ k' = k ∧ first' = first ∧
      ((0 < j.val ∧ j.val-1 = i ∧ e = lowerIncoming first' j) ∨
       (j.val+1 < (lowerPoints 31 0 first').length ∧ j.val = i ∧
        e = lowerOutgoing first' j)) := by
  obtain hin | hout | hfinal := serialTile_face_cases
    (lowerPoints 31 0 first') (31,8,5)
    (.route μ' p' k' (.lowerStart first'))
    (fun n => .route μ' p' k' (.lowerEdge first' n))
    (some (xm, .west (Tile.Construction.Passes.Delay.West.label μ' p' k' .entrance))) j e
    (.route μ p k (.lowerEdge first i)) hf
  · obtain ⟨he,hg⟩ := hin
    by_cases hz : j.val = 0
    · simp [hz] at hg
    · simp only [hz,↓reduceIte,Label.route.injEq,RoutePort.lowerEdge.injEq] at hg
      obtain ⟨hμ,hp,hk,hfirst,hi⟩ := hg
      exact ⟨hμ,hp,hk,hfirst,Or.inl ⟨by omega,hi,he⟩⟩
  · obtain ⟨hn,he,hg⟩ := hout
    simp only [Label.route.injEq,RoutePort.lowerEdge.injEq] at hg
    obtain ⟨hμ,hp,hk,hfirst,hi⟩ := hg
    exact ⟨hμ,hp,hk,hfirst,Or.inr ⟨hn,hi,by simpa [lowerOutgoing,hn] using he⟩⟩
  · simp at hfinal

/-- At the receiving face of an internal edge, the emitting source index
is impossible; the source tile must be the next cell of this exact path. -/
theorem lowerEdge_receiver_eq (μ μ' : Mode) (p p' : Parity) (k k' : DKey)
    (first first' : Bool) (i : Fin (lowerPoints 31 0 first).length)
    (hi : i.val+1 < (lowerPoints 31 0 first).length)
    (j : Fin (lowerPoints 31 0 first').length)
    (hf : lowerTile μ' p' k' first' 31 0 j (lowerOutgoing first i).opposite =
      some (.route μ p k (.lowerEdge first i.val))) :
    lowerTile μ' p' k' first' 31 0 j =
      lowerTile μ p k first 31 0 ⟨i.val+1,hi⟩ := by
  obtain ⟨hμ,hp,hk,hfirst,hin | hout⟩ :=
    lowerEdge_face_source μ μ' p p' k k' first first' i.val j _ hf
  · subst μ'; subst p'; subst k'; subst first'
    have hj : j = ⟨i.val+1,hi⟩ := by
      apply Fin.ext
      change j.val = i.val+1
      omega
    subst j
    rfl
  · subst μ'; subst p'; subst k'; subst first'
    have hj : j = i := Fin.ext hout.2.1
    subst j
    exact False.elim (Direction.opposite_ne_self _ hout.2.2)

open Tile.Construction.Passes.Delay.StructuralRouteRoles

open Tile.Construction.Passes.Delay.StructuralSerialReceivers

open Tile.Construction.Passes.Delay.Inventory

open Tile.Construction.Passes.Delay.Station

open Tile.Construction.Passes.Delay.StructuralWestExclusion

/-- All other route roles are excluded by source label constructors. -/
theorem role_lowerEdge_receiver_eq (μ μ' : Mode) (p p' : Parity) (k k' : DKey)
    (first : Bool) (i : Fin (lowerPoints 31 0 first).length)
    (hi : i.val+1 < (lowerPoints 31 0 first).length) (r : Role k')
    (hf : roleTile μ' p' k' r (lowerOutgoing first i).opposite =
      some (.route μ p k (.lowerEdge first i.val))) :
    roleTile μ' p' k' r = lowerTile μ p k first 31 0 ⟨i.val+1,hi⟩ := by
  cases r with
  | lowerFirst h j => exact lowerEdge_receiver_eq μ μ' p p' k k' first true i hi j hf
  | lowerMiddle h j => exact lowerEdge_receiver_eq μ μ' p p' k k' first false i hi j hf
  | «prefix» j =>
    apply False.elim
    apply serialTile_ne_face (prefixPoints 31 0 k') (31,1,0)
      (.resetStart μ' p' (.live k')) (prefixEdge μ' p' k')
      (prefixFinal μ' p' k') j (.route μ p k (.lowerEdge first i.val))
      (lowerOutgoing first i).opposite (by simp)
      (by intro n; cases k' <;> simp [prefixEdge]) ?_ hf
    intro d l hfinal hd
    cases k' with
    | idle phase => simp [prefixFinal] at hfinal; cases hfinal; subst l; simp
    | deposit phase bit initial final =>
      cases final <;> simp [prefixFinal] at hfinal <;> cases hfinal <;> subst l <;> simp
    | dormant => simp [prefixFinal] at hfinal
  | tailFork h =>
    simp only [roleTile,tailForkTile] at hf
    split_ifs at hf <;> simp_all
  | middleFork h =>
    simp only [roleTile,middleForkTile] at hf
    split_ifs at hf <;> simp_all
  | west h j =>
    simp only [roleTile,westTile,Tile.Construction.Passes.Delay.West.westTile] at hf
    split_ifs at hf <;> simp_all
  | head h j =>
    apply False.elim
    apply serialTile_ne_face (headPoints (-1) 0) (-1,8,5)
      (.route μ' p' k' .upperStart) (fun n => .route μ' p' k' (.headEdge n))
      (some (zp,nextLaunch μ' p' k')) j (.route μ p k (.lowerEdge first i.val))
      (lowerOutgoing first i).opposite (by simp) (by intro n; simp) ?_ hf
    intro d l hfinal hd
    cases hfinal
    simp [nextLaunch]

/-- Lift source-role uniqueness and station exclusion to the joint family.
The positive member must be an actual route-family tile, not an arbitrary key. -/
theorem delayFamily_fibre_singleton (e : Direction 3) (g : Label)
    (target : PhysicalTile 3 Label)
    (hstation : ∀ t ∈ stationFamily.stock, t e ≠ some g)
    (hrole : ∀ (μ : Mode) (p : Parity) (k : DKey) (r : Role k),
      roleTile μ p k r e = some g → roleTile μ p k r = target)
    (hmem : target ∈ routeFamily.stock) (hface : target e = some g) :
    delayFamily.fibre e (some g) = {target} := by
  ext t
  rw [Tile.Construction.Family.Family.mem_fibre]
  constructor
  · rintro ⟨ht,hf⟩
    rw [mem_delayFamily_stock_iff] at ht
    rcases ht with ht | ht
    · exact False.elim (hstation t ht hf)
    · obtain ⟨⟨⟨μ,p,s⟩,r⟩,hr⟩ := Tile.Construction.Family.Family.mem_stock.mp ht
      change roleTile μ p (keyOf s.val) r = t at hr
      rw [← hr] at hf ⊢
      simpa only [Finset.mem_singleton] using hrole μ p (keyOf s.val) r hf
  · intro ht
    have heq : t = target := by simpa using ht
    subst t
    exact ⟨(mem_delayFamily_stock_iff _).mpr (Or.inr hmem),hface⟩

/-- The entire operational family has exactly the next source lower tile
at an internal receiving face; station exclusion is consumed here. -/
theorem delayFamily_lowerEdge_fibre (μ : Mode) (p : Parity) (s : DState)
    (hs : Tile.Construction.Passes.Delay.West.continuing (keyOf s) = true)
    (first : Bool) (i : Fin (lowerPoints 31 0 first).length)
    (hi : i.val+1 < (lowerPoints 31 0 first).length) :
    delayFamily.fibre (lowerOutgoing first i).opposite
      (some (.route μ p (keyOf s) (.lowerEdge first i.val))) =
      {lowerTile μ p (keyOf s) first 31 0 ⟨i.val+1,hi⟩} := by
  apply delayFamily_fibre_singleton
  · exact fun t ht => stationFamily_noRoute _ μ p (keyOf s) (.lowerEdge first i.val) t ht
  · intro μ' p' k' r hf
    exact role_lowerEdge_receiver_eq μ μ' p p' (keyOf s) k' first i hi r hf
  · have hlive : (keyOf s).live = true := by
      cases hk : keyOf s <;> simp_all [Tile.Construction.Passes.Delay.West.continuing,DKey.live]
    cases first
    · exact Tile.Construction.Family.Family.gen_mem_stock routeFamily
        ⟨(μ,p,⟨s,hlive⟩),.lowerMiddle hs ⟨i.val+1,hi⟩⟩
    · exact Tile.Construction.Family.Family.gen_mem_stock routeFamily
        ⟨(μ,p,⟨s,hlive⟩),.lowerFirst hs ⟨i.val+1,hi⟩⟩
  · rw [← (lower_internal_geometry first i hi).2]
    simpa [lowerTile,lowerIncoming,Tile.Construction.Passes.Delay.West.label] using
        serialTile_incoming_face
      (lowerPoints 31 0 first) (31,8,5)
      (.route μ p (keyOf s) (.lowerStart first))
      (fun n => .route μ p (keyOf s) (.lowerEdge first n))
      (some (xm,.west (Tile.Construction.Passes.Delay.West.label μ p (keyOf s) .entrance)))
          ⟨i.val+1,hi⟩

/-- The last west tile is received by the keyed middle fork. The generic
west classifier simultaneously excludes every serial source role. -/
theorem delayFamily_west_arrive_fibre (μ : Mode) (p : Parity) (s : DState)
    (hs : Tile.Construction.Passes.Delay.West.continuing (keyOf s) = true) :
    delayFamily.fibre xp
      (some (.west (Tile.Construction.Passes.Delay.West.label μ p (keyOf s) .arrive))) =
      {middleForkTile μ p (keyOf s)} := by
  apply delayFamily_fibre_singleton
  · exact fun t ht => stationFamily_noWest xp _ t ht
  · intro μ' p' k' r hf
    obtain ⟨h,j,hr⟩ | ⟨h,hr⟩ :=
      Tile.Construction.Passes.Delay.StructuralWestJoint.role_receiver_west_or_middle μ μ' p p'
          (keyOf s) k' .arrive r hf
    · subst r
      have hw : Tile.Construction.Passes.Delay.West.label μ' p' k'
          (Tile.Construction.Passes.Delay.West.incoming j) =
          Tile.Construction.Passes.Delay.West.label μ p (keyOf s) .arrive := by
        simpa only [roleTile,westTile,(Tile.Construction.Passes.Delay.West.west_faces μ' p' k' j).1,
          Option.map_some,Option.some.injEq,Label.west.injEq] using hf
      exact False.elim (Tile.Construction.Passes.Delay.StructuralWestJoint.incoming_ne_arrive j
        (congrArg Tile.Construction.Passes.Delay.West.WestLabel.port hw))
    · subst r
      have hw : Tile.Construction.Passes.Delay.West.label μ' p' k' .arrive =
          Tile.Construction.Passes.Delay.West.label μ p (keyOf s) .arrive := by
        simpa [roleTile,middleForkTile,xp,xm,zm,zp,Tile.Construction.Passes.Delay.West.label] using
            hf
      have hμ : μ' = μ := congrArg Tile.Construction.Passes.Delay.West.WestLabel.mode hw
      have hp : p' = p := congrArg Tile.Construction.Passes.Delay.West.WestLabel.parity hw
      have hk : k' = keyOf s := congrArg Tile.Construction.Passes.Delay.West.WestLabel.key hw
      subst μ'; subst p'
      simpa only [roleTile,hk]
  · have hlive : (keyOf s).live = true := by
      cases hk : keyOf s <;> simp_all [Tile.Construction.Passes.Delay.West.continuing,DKey.live]
    exact Tile.Construction.Family.Family.gen_mem_stock routeFamily ⟨(μ,p,⟨s,hlive⟩),.middleFork hs⟩
  · simp [middleForkTile,xp,xm,zm,zp,Tile.Construction.Passes.Delay.West.label]

end Tile.Construction.Passes.Delay.SegmentReceivers



end

-- source: Tile.Construction.Passes.Delay.Positions
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.Positions

open Tile.Geometry

open Tile.Checker.FiniteSingletonTrace

open Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.Core

open Tile.Construction.Passes.Delay.Reader

open Tile.Construction.Passes.Delay.Guide

open Tile.Construction.Passes.Delay.Store

open Tile.Construction.Passes.Delay.Return

open Tile.Construction.Passes.Delay.Station

open Tile.Construction.Passes.Delay.Driver

/-- Project the source store path before checking any coordinate relation. -/
theorem rawStore_positions (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    (rawStorePiece μ p s b).map Prod.fst =
      rawStorePositions p b (delta s b).1 := by
  cases p <;>
    simp only [rawStorePiece, rawStorePositions, evenTerminal, oddTerminal,
      List.map_append, List.map_cons, List.map_nil, List.map_map,
      Function.comp_def, Prod.fst] <;>
    rfl

theorem mapStoreInsertion (y x : Int)
    (xs : List (Position 3 × PhysicalTile 3 Tile.Construction.Passes.Delay.Core.Label))
    (change : Position 3 → PhysicalTile 3 Tile.Construction.Passes.Delay.Core.Label →
      PhysicalTile 3 Tile.Construction.Passes.Delay.Core.Label)
    (bridge : Position 3 × PhysicalTile 3 Tile.Construction.Passes.Delay.Core.Label)
    (hbridge : bridge.1 = pos x y 2) :
    (xs.flatMap fun (q,t) =>
      let translated := (northShift y q, change q t)
      if q = pos x y 2 then [bridge,translated] else [translated]).map Prod.fst =
    (xs.map Prod.fst).flatMap (fun q =>
      if q = pos x y 2 then [pos x y 2,northShift y q]
      else [northShift y q]) := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
      rcases a with ⟨q,t⟩
      by_cases hq : q = pos x y 2
      · simp only [List.flatMap_cons, hq, ↓reduceIte, List.map_append,
          List.map_cons, List.map_nil, Prod.fst, hbridge, ih]
      · simp only [List.flatMap_cons, hq, ↓reduceIte, List.map_append,
          List.map_cons, List.map_nil, Prod.fst, ih]

theorem nativeStore_positions (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    (nativeStorePiece μ p s b).map Prod.fst =
      nativeStorePositions p b (delta s b).1 := by
  simpa only [nativeStorePiece, nativeStorePositions,
    rawStore_positions, storeBridge] using
    mapStoreInsertion (sourceStoreY (delta s b).1) (storeX p)
      (rawStorePiece μ p s b) (changedStoreTile μ p s b)
      (storeBridge μ p s b) rfl

theorem nativeStorePositions_nodup (p : Parity) (b w : Bool) :
    (nativeStorePositions p b w).Nodup := by
  cases p <;> cases b <;> cases w <;>
    decide

theorem mapReturnInsertion {α : Type}
    (xs : List α) (point : α → Position 3)
    (tile : α → PhysicalTile 3 Tile.Construction.Passes.Delay.Core.Label)
    (cross : α → Bool)
    (bridge : Position 3 × PhysicalTile 3 Tile.Construction.Passes.Delay.Core.Label) :
    (xs.flatMap fun i =>
      let translated := (point i, tile i)
      if cross i then [translated, bridge] else [translated]).map Prod.fst =
    xs.flatMap (fun i => if cross i then [point i, bridge.1] else [point i]) := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
      cases hc : cross i <;>
        simp [List.flatMap_cons, hc, List.map_append, ih]

theorem nativeReturn_positions (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    (nativeReturnPiece μ p s b).map Prod.fst =
      nativeReturnPositions p (delta s b).1 := by
  simp only [nativeReturnPiece, List.map_append]
  rw [show (nativeReturnPath μ p s b).map Prod.fst =
      returnPathPositions p (delta s b).1 by
    simpa only [nativeReturnPath, returnPathPositions, returnBridge] using
      mapReturnInsertion
        (List.finRange (returnPoints p (delta s b).1).length)
        (fun i => let q := returnPoint p (delta s b).1 i;
          northShift (sourceStoreY (delta s b).1) (pos q.1 q.2.1 q.2.2))
        (changedReturnTile μ p s b)
        (crossesDown p (delta s b).1)
        (returnBridge μ p s b)]
  cases p <;>
    simp [nativeReturnPositions, oddLoTail, evenLoTail]

/-- Four parity/write coordinate cases, with no state or tile labels. -/
theorem nativeReturnPositions_nodup (p : Parity) (w : Bool) :
    (nativeReturnPositions p w).Nodup := by
  cases p <;> cases w <;>
    decide

theorem localMoves_positions (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    (localMoves μ p s b).map Prod.fst =
      stationPositions p b (delta s b).1 := by
  simp only [localMoves, stationPiece, nativeStationPiece,
    List.map_append, List.map_cons, List.map_nil, Prod.fst]
  rw [nativeStore_positions, nativeReturn_positions]
  rfl

theorem readerCells_nodup (b : Bool) :
    (readerPositions b).Nodup := by
  cases b <;> decide

theorem guideCells_nodup : guidePositions.Nodup := by
  decide

theorem guideForkPositions_nodup :
    (guidePositions ++ [pos 31 1 0]).Nodup := by
  apply List.Nodup.append guideCells_nodup (by simp)
  apply List.disjoint_left.mpr
  intro q hq hsingle
  simp only [List.mem_singleton] at hsingle
  subst q
  exact (by decide : pos 31 1 0 ∉ guidePositions) hq

theorem readerStore_disjoint (p : Parity) (b w : Bool) :
    List.Disjoint (readerPositions b) (nativeStorePositions p b w) := by
  have hall : (readerPositions b).all (fun q =>
      decide (q ∉ nativeStorePositions p b w)) = true := by
    cases p <;> cases b <;> cases w <;> decide
  apply List.disjoint_left.mpr
  intro q hq hq'
  have hnot : q ∉ nativeStorePositions p b w := by
    simpa only [decide_eq_true_eq] using List.all_eq_true.mp hall q hq
  exact hnot hq'

theorem disjoint_of_all {xs ys : List (Position 3)}
    (h : xs.all (fun q => decide (q ∉ ys)) = true) :
    List.Disjoint xs ys := by
  apply List.disjoint_left.mpr
  intro q hq hq'
  have hnot : q ∉ ys := by
    simpa only [decide_eq_true_eq] using List.all_eq_true.mp h q hq
  exact hnot hq'

theorem readerReturn_disjoint (p : Parity) (b w : Bool) :
    List.Disjoint (readerPositions b) (nativeReturnPositions p w) := by
  apply disjoint_of_all
  cases p <;> cases b <;> cases w <;> decide

theorem readerGuideFork_disjoint (b : Bool) :
    List.Disjoint (readerPositions b) (guidePositions ++ [pos 31 1 0]) := by
  apply disjoint_of_all
  cases b <;> decide

theorem storeReturn_disjoint (p : Parity) (b w : Bool) :
    List.Disjoint (nativeStorePositions p b w) (nativeReturnPositions p w) := by
  apply disjoint_of_all
  cases p <;> cases b <;> cases w <;> decide

theorem storePositions_x_upper (p : Parity) (b w : Bool) :
    ∀ q ∈ nativeStorePositions p b w, q 0 ≤ 2 := by
  have h : (nativeStorePositions p b w).all (fun q => decide (q 0 ≤ 2)) = true := by
    cases p <;> cases b <;> cases w <;> decide
  intro q hq
  simpa only [decide_eq_true_eq] using List.all_eq_true.mp h q hq

theorem returnPositions_x_upper (p : Parity) (w : Bool) :
    ∀ q ∈ nativeReturnPositions p w, q 0 ≤ 7 := by
  have h : (nativeReturnPositions p w).all (fun q => decide (q 0 ≤ 7)) = true := by
    cases p <;> cases w <;> decide
  intro q hq
  simpa only [decide_eq_true_eq] using List.all_eq_true.mp h q hq

theorem guideFork_x_lower :
    ∀ q ∈ guidePositions ++ [pos 31 1 0], 8 ≤ q 0 := by
  have h : (guidePositions ++ [pos 31 1 0]).all (fun q => decide (8 ≤ q 0)) = true := by
    decide
  intro q hq
  simpa only [decide_eq_true_eq] using List.all_eq_true.mp h q hq

theorem storeGuideFork_disjoint (p : Parity) (b w : Bool) :
    List.Disjoint (nativeStorePositions p b w) (guidePositions ++ [pos 31 1 0]) := by
  apply List.disjoint_left.mpr
  intro q hstore hguide
  have hlow := guideFork_x_lower q hguide
  have hhigh := storePositions_x_upper p b w q hstore
  omega

theorem returnGuideFork_disjoint (p : Parity) (w : Bool) :
    List.Disjoint (nativeReturnPositions p w) (guidePositions ++ [pos 31 1 0]) := by
  apply List.disjoint_left.mpr
  intro q hreturn hguide
  have hlow := guideFork_x_lower q hguide
  have hhigh := returnPositions_x_upper p w q hreturn
  omega

theorem stationPositions_nodup (p : Parity) (b w : Bool) :
    (stationPositions p b w).Nodup := by
  simp only [stationPositions, List.append_assoc]
  apply List.Nodup.append (readerCells_nodup b)
  · apply List.Nodup.append (nativeStorePositions_nodup p b w)
    · apply List.Nodup.append (nativeReturnPositions_nodup p w)
        guideForkPositions_nodup (returnGuideFork_disjoint p w)
    · apply List.disjoint_left.mpr
      intro q hstore htail
      rcases List.mem_append.mp htail with hreturn | hguide
      · exact (List.disjoint_left.mp (storeReturn_disjoint p b w)) hstore hreturn
      · exact (List.disjoint_left.mp (storeGuideFork_disjoint p b w)) hstore hguide
  · apply List.disjoint_left.mpr
    intro q hreader htail
    rcases List.mem_append.mp htail with hstore | htail
    · exact (List.disjoint_left.mp (readerStore_disjoint p b w)) hreader hstore
    rcases List.mem_append.mp htail with hreturn | hguide
    · exact (List.disjoint_left.mp (readerReturn_disjoint p b w)) hreader hreturn
    · exact (List.disjoint_left.mp (readerGuideFork_disjoint b)) hreader hguide

/-- The complete station's actual source positions satisfy the driver Nodup
premise without evaluating any tile stock or control-state table. -/
theorem localMoves_positions_nodup
    (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    ((localMoves μ p s b).map Prod.fst).Nodup := by
  rw [localMoves_positions]
  exact stationPositions_nodup p b (delta s b).1

end Tile.Construction.Passes.Delay.Positions



end

-- source: Tile.Construction.Passes.Delay.SegmentStarts
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.SegmentStarts

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.Control Tile.Construction.Passes.Delay.Core

open Tile.Construction.Passes.Delay.StructuralRouteGeometry

open Tile.Construction.Passes.Delay.StructuralRoutePrefix

open Tile.Construction.Passes.Delay.StructuralRouteContinuation

open Tile.Construction.Passes.Delay.StructuralRouteRoles

open Tile.Construction.Passes.Delay.SerialClassifier

open Tile.Construction.Passes.Delay.StructuralSerialReceivers

open Tile.Construction.Passes.Delay.SegmentGeometry Tile.Construction.Passes.Delay.SegmentReceivers

open Tile.Construction.Passes.Delay.Inventory Tile.Construction.Passes.Delay.Station

open Tile.Construction.Passes.Delay.StructuralWestExclusion

/-- A glue excluded from every internal and final output can occur only
at serial index zero, as the declared incoming label. -/
theorem serial_start_source (xs : List Tile.Construction.Passes.Fan.StructuralGuide.Pt)
    (producer : Tile.Construction.Passes.Fan.StructuralGuide.Pt) (incoming : Label)
    (edge : Nat → Label) (finalPort : Option (Direction 3 × Label))
    (j : Fin xs.length) (e : Direction 3) (g : Label)
    (hedge : ∀ n, edge n ≠ g)
    (hfinal : ∀ d l, finalPort = some (d,l) → l ≠ g)
    (hf : serialTile xs producer incoming edge finalPort j e = some g) :
    j.val = 0 ∧ incoming = g := by
  obtain ⟨he,hg⟩ | ⟨hn,he,hg⟩ | ⟨hn,hg⟩ :=
    serialTile_face_cases xs producer incoming edge finalPort j e g hf
  · by_cases hz : j.val = 0
    · exact ⟨hz,by simpa only [hz,↓reduceIte] using hg⟩
    · exact False.elim (hedge _ (by simpa only [hz,↓reduceIte] using hg))
  · exact False.elim (hedge _ hg)
  · exact False.elim (hfinal e g hg rfl)

theorem lowerStart_receiver_eq (μ μ' : Mode) (p p' : Parity) (k k' : DKey)
    (first first' : Bool) (j : Fin (lowerPoints 31 0 first').length)
    (hf : lowerTile μ' p' k' first' 31 0 j zp =
      some (.route μ p k (.lowerStart first))) :
    lowerTile μ' p' k' first' 31 0 j = lowerTile μ p k first 31 0 (lowerZero first) := by
  obtain ⟨hj,hg⟩ := serial_start_source (lowerPoints 31 0 first') (31,8,5)
    (.route μ' p' k' (.lowerStart first'))
    (fun n => .route μ' p' k' (.lowerEdge first' n))
    (some (xm,.west (Tile.Construction.Passes.Delay.West.label μ' p' k' .entrance))) j zp
    (.route μ p k (.lowerStart first)) (by intro n; simp)
    (by intro d l h; cases h; simp) hf
  simp only [Label.route.injEq,RoutePort.lowerStart.injEq] at hg
  obtain ⟨hμ,hp,hk,hfirst⟩ := hg
  subst μ'; subst p'; subst k'; subst first'
  have hidx : j = lowerZero first := Fin.ext hj
  subst j
  rfl

/-- Only the lower source's zero index receives a lowerStart glue on zp. -/
theorem role_lowerStart_receiver_eq (μ μ' : Mode) (p p' : Parity) (k k' : DKey)
    (first : Bool) (r : Role k')
    (hf : roleTile μ' p' k' r zp = some (.route μ p k (.lowerStart first))) :
    roleTile μ' p' k' r = lowerTile μ p k first 31 0 (lowerZero first) := by
  cases r with
  | lowerFirst h j => exact lowerStart_receiver_eq μ μ' p p' k k' first true j hf
  | lowerMiddle h j => exact lowerStart_receiver_eq μ μ' p p' k k' first false j hf
  | «prefix» j =>
    apply False.elim
    apply serialTile_ne_face (prefixPoints 31 0 k') (31,1,0)
      (.resetStart μ' p' (.live k')) (prefixEdge μ' p' k') (prefixFinal μ' p' k') j
      (.route μ p k (.lowerStart first)) zp (by simp)
      (by intro n; cases k' <;> simp [prefixEdge]) ?_ hf
    intro d l hfinal hd
    cases k' with
    | idle phase => simp [prefixFinal] at hfinal; cases hfinal; subst l; simp
    | deposit phase bit initial final =>
      cases final <;> simp [prefixFinal] at hfinal <;> cases hfinal <;> subst l <;> simp
    | dormant => simp [prefixFinal] at hfinal
  | tailFork h => simp [roleTile,tailForkTile,zp,xp,zm] at hf
  | middleFork h => simp [roleTile,middleForkTile,zp,xp,zm] at hf
  | west h j => simp [roleTile,westTile,Tile.Construction.Passes.Delay.West.westTile,zp,xp,xm] at hf
  | head h j =>
    apply False.elim
    apply serialTile_ne_face (headPoints (-1) 0) (-1,8,5)
      (.route μ' p' k' .upperStart) (fun n => .route μ' p' k' (.headEdge n))
      (some (zp,nextLaunch μ' p' k')) j (.route μ p k (.lowerStart first)) zp
      (by simp) (by intro n; simp) ?_ hf
    intro d l hfinal hd
    cases hfinal
    simp [nextLaunch]

theorem delayFamily_lowerStart_fibre (μ : Mode) (p : Parity) (s : DState)
    (hs : Tile.Construction.Passes.Delay.West.continuing (keyOf s) = true) (first : Bool) :
    delayFamily.fibre zp (some (.route μ p (keyOf s) (.lowerStart first))) =
      {lowerTile μ p (keyOf s) first 31 0 (lowerZero first)} := by
  apply delayFamily_fibre_singleton
  · exact fun t ht => stationFamily_noRoute zp μ p (keyOf s) (.lowerStart first) t ht
  · intro μ' p' k' r hf
    exact role_lowerStart_receiver_eq μ μ' p p' (keyOf s) k' first r hf
  · have hlive : (keyOf s).live = true := by
      cases hk : keyOf s <;> simp_all [Tile.Construction.Passes.Delay.West.continuing,DKey.live]
    cases first
    · exact Tile.Construction.Family.Family.gen_mem_stock routeFamily
        ⟨(μ,p,⟨s,hlive⟩),.lowerMiddle hs (lowerZero false)⟩
    · exact Tile.Construction.Family.Family.gen_mem_stock routeFamily
        ⟨(μ,p,⟨s,hlive⟩),.lowerFirst hs (lowerZero true)⟩
  · have hin : lowerIncoming first (lowerZero first) = zp := by cases first <;> decide
    rw [← hin]
    simpa [lowerTile,lowerIncoming,lowerZero,Tile.Construction.Passes.Delay.West.label] using
      serialTile_incoming_face (lowerPoints 31 0 first) (31,8,5)
        (.route μ p (keyOf s) (.lowerStart first))
        (fun n => .route μ p (keyOf s) (.lowerEdge first n))
        (some (xm,.west (Tile.Construction.Passes.Delay.West.label μ p (keyOf s) .entrance)))
            (lowerZero first)

/-- Both lower shapes exclude the upper-start glue by keyed port tags. -/
theorem lower_ne_upperStart (μ μ' : Mode) (p p' : Parity) (k k' : DKey)
    (first : Bool) (j : Fin (lowerPoints 31 0 first).length) :
    lowerTile μ' p' k' first 31 0 j zm ≠ some (.route μ p k .upperStart) := by
  apply serialTile_ne_face (lowerPoints 31 0 first) (31,8,5)
    (.route μ' p' k' (.lowerStart first))
    (fun n => .route μ' p' k' (.lowerEdge first n))
    (some (xm,.west (Tile.Construction.Passes.Delay.West.label μ' p' k' .entrance))) j
    (.route μ p k .upperStart) zm (by simp) (by intro n; simp)
  intro d l h hd
  cases h
  simp

/-- Only head zero receives the final fork's upper-start glue on zm. -/
theorem role_upperStart_receiver_eq (μ μ' : Mode) (p p' : Parity) (k k' : DKey)
    (r : Role k')
    (hf : roleTile μ' p' k' r zm = some (.route μ p k .upperStart)) :
    roleTile μ' p' k' r = headTile μ p k (nextLaunch μ p k) (-1) 0 headZero := by
  cases r with
  | lowerFirst h j => exact False.elim (lower_ne_upperStart μ μ' p p' k k' true j hf)
  | lowerMiddle h j => exact False.elim (lower_ne_upperStart μ μ' p p' k k' false j hf)
  | «prefix» j =>
    apply False.elim
    apply serialTile_ne_face (prefixPoints 31 0 k') (31,1,0)
      (.resetStart μ' p' (.live k')) (prefixEdge μ' p' k') (prefixFinal μ' p' k') j
      (.route μ p k .upperStart) zm (by simp)
      (by intro n; cases k' <;> simp [prefixEdge]) ?_ hf
    intro d l hfinal hd
    cases k' with
    | idle phase => simp [prefixFinal] at hfinal; cases hfinal; subst l; simp
    | deposit phase bit initial final =>
      cases final <;> simp [prefixFinal] at hfinal <;> cases hfinal <;> subst l <;> simp
    | dormant => simp [prefixFinal] at hfinal
  | tailFork h => simp [roleTile,tailForkTile,zp,xp,zm] at hf
  | middleFork h => simp [roleTile,middleForkTile,zp,xp,zm] at hf
  | west h j => simp [roleTile,westTile,Tile.Construction.Passes.Delay.West.westTile,zm,xp,xm] at hf
  | head h j =>
    obtain ⟨hj,hg⟩ := serial_start_source (headPoints (-1) 0) (-1,8,5)
      (.route μ' p' k' .upperStart) (fun n => .route μ' p' k' (.headEdge n))
      (some (zp,nextLaunch μ' p' k')) j zm (.route μ p k .upperStart)
      (by intro n; simp) (by intro d l h; cases h; simp [nextLaunch]) hf
    simp only [Label.route.injEq] at hg
    obtain ⟨hμ,hp,hk,hport⟩ := hg
    subst μ'; subst p'; subst k'
    have hidx : j = headZero := Fin.ext hj
    subst j
    rfl

theorem delayFamily_upperStart_fibre (μ : Mode) (p : Parity) (s : DState)
    (hs : Tile.Construction.Passes.Delay.West.continuing (keyOf s) = true) :
    delayFamily.fibre zm (some (.route μ p (keyOf s) .upperStart)) =
      {headTile μ p (keyOf s) (nextLaunch μ p (keyOf s)) (-1) 0 headZero} := by
  apply delayFamily_fibre_singleton
  · exact fun t ht => stationFamily_noRoute zm μ p (keyOf s) .upperStart t ht
  · intro μ' p' k' r hf
    exact role_upperStart_receiver_eq μ μ' p p' (keyOf s) k' r hf
  · have hlive : (keyOf s).live = true := by
      cases hk : keyOf s <;> simp_all [Tile.Construction.Passes.Delay.West.continuing,DKey.live]
    exact Tile.Construction.Family.Family.gen_mem_stock routeFamily
        ⟨(μ,p,⟨s,hlive⟩),.head hs headZero⟩
  · have hin : Tile.Construction.Passes.Fan.StructuralGuide.toward
      (point (headPoints (-1) 0) headZero)
        (prior (headPoints (-1) 0) (-1,8,5) headZero) = zm := by decide
    rw [← hin]
    simpa [headTile,headZero] using serialTile_incoming_face
      (headPoints (-1) 0) (-1,8,5) (.route μ p (keyOf s) .upperStart)
      (fun n => .route μ p (keyOf s) (.headEdge n))
      (some (zp,nextLaunch μ p (keyOf s))) headZero

end Tile.Construction.Passes.Delay.SegmentStarts



end

-- source: Tile.Construction.Family.F0Four
section

set_option autoImplicit false

namespace Tile.Construction.Family.F0Four

open Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Family.F0TaggedCore

theorem stock :
    family.stock =
      ((trvTagged.stock ∪ dlyTagged.stock) ∪ lftTagged.stock) ∪
        tdmTagged.stock := by
  simp [family, Tile.Construction.Family.Family.stock_union]

theorem mem_stock_iff (t : PhysicalTile 3 FGlue) :
    t ∈ family.stock ↔
      t ∈ trvTagged.stock ∨ t ∈ dlyTagged.stock ∨
      t ∈ lftTagged.stock ∨ t ∈ tdmTagged.stock := by
  simp [stock]

end Tile.Construction.Family.F0Four



end

-- source: Tile.Construction.Passes.Delay.StageGeometry
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.Control

end Tile.Construction.Passes.Delay.Control

namespace Tile.Construction.Passes.Delay.StageGeometry

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.StructuralRouteGeometry

open Tile.Construction.Passes.Delay.StructuralRoutePrefix

open Tile.Construction.Passes.Delay.StructuralRouteContinuation

open Tile.Construction.Passes.Delay.SegmentGeometry

open Tile.Construction.Passes.Delay.Positions

/-- Scheduled output phases place the deposit offset between 1 and 17.
This arithmetic fact is checked on the source 32-phase controller only. -/
theorem depositOffset_bounds : ∀ ph : Fin 32, outputPhase ph = true →
    1 ≤ depositOffset ph.val ∧ depositOffset ph.val ≤ 17 := by decide

/-- The actual controller supplies both the coordinate offset bounds and
the exceptional first/final conditions needed by stage geometry. -/
theorem keyOf_deposit_conditions (s : DState) (ph : Nat) (bit first final : Bool)
    (hkey : keyOf s = .deposit ph bit first final) :
    1 ≤ depositOffset ph ∧ depositOffset ph ≤ 17 ∧
    (first = true → depositOffset ph = 17) ∧
    (final = true → bit = true ∧ first = false) := by
  rcases s with ⟨sv,hvalid⟩
  cases sv with
  | idle n => simp [keyOf] at hkey
  | output n f held seen =>
    by_cases hguard : (!seen && (!held || f)) = true
    · simp [keyOf,hguard] at hkey
    · have heq : DKey.deposit n.val held f (!seen) = .deposit ph bit first final := by
        simpa [keyOf,hguard] using hkey
      have hh : n.val = ph ∧ held = bit ∧ f = first ∧ (!seen) = final := by
        simpa only [DKey.deposit.injEq] using heq
      rcases hh with ⟨hph,hbit,hfirst,hfinal⟩
      subst ph; subst bit; subst first; subst final
      have hv : outputPhase n = true ∧ (!f || n.val == 0) = true := by
        simpa only [valid,Bool.and_eq_true] using hvalid
      have hb := depositOffset_bounds n hv.1
      refine ⟨hb.1,hb.2,?_,?_⟩
      · intro hf
        have hn : n.val = 0 := by simpa [hf] using hv.2
        simp [depositOffset,hn]
      · intro hfinal
        cases f <;> cases held <;> cases seen <;> simp_all

end Tile.Construction.Passes.Delay.StageGeometry



end

-- source: Tile.Construction.Passes.Delay.HeadGeometry
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.HeadGeometry

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.StructuralRouteGeometry

open Tile.Construction.Passes.Delay.StructuralRoutePrefix

open Tile.Construction.Passes.Delay.StructuralRouteContinuation

open Tile.Construction.Passes.Delay.StageGeometry

/-- Every internal source edge reaches the next head cell on its receiving face. -/
theorem head_internal_geometry : ∀ i : Fin (headPoints (-1) 0).length,
    ∀ h : i.val+1 < (headPoints (-1) 0).length,
      nbr (headPosition i) (headOutgoing i) = headPosition ⟨i.val+1,h⟩ ∧
      headIncoming ⟨i.val+1,h⟩ = (headOutgoing i).opposite := by decide

end Tile.Construction.Passes.Delay.HeadGeometry



end

-- source: Tile.Construction.Passes.Delay.HeadReceivers
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.HeadReceivers

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.Control Tile.Construction.Passes.Delay.Core

open Tile.Construction.Passes.Delay.StructuralRouteGeometry

open Tile.Construction.Passes.Delay.StructuralRoutePrefix

open Tile.Construction.Passes.Delay.StructuralRouteContinuation

open Tile.Construction.Passes.Delay.StructuralRouteRoles

open Tile.Construction.Passes.Delay.SerialClassifier

open Tile.Construction.Passes.Delay.StructuralSerialReceivers

open Tile.Construction.Passes.Delay.HeadGeometry Tile.Construction.Passes.Delay.SegmentReceivers

open Tile.Construction.Passes.Delay.Inventory Tile.Construction.Passes.Delay.Station

open Tile.Construction.Passes.Delay.StructuralWestExclusion

/-- A head edge can occur only as the preceding input or current output
of the same mode/parity/key and source index. -/
theorem headEdge_face_source (μ μ' : Mode) (p p' : Parity) (k k' : DKey)
    (i : Nat) (j : Fin (headPoints (-1) 0).length) (e : Direction 3)
    (hf : headTile μ' p' k' (nextLaunch μ' p' k') (-1) 0 j e =
      some (.route μ p k (.headEdge i))) :
    μ' = μ ∧ p' = p ∧ k' = k ∧
      ((0 < j.val ∧ j.val-1 = i ∧ e = headIncoming j) ∨
       (j.val+1 < (headPoints (-1) 0).length ∧ j.val = i ∧ e = headOutgoing j)) := by
  obtain hin | hout | hfinal := serialTile_face_cases
    (headPoints (-1) 0) (-1,8,5) (.route μ' p' k' .upperStart)
    (fun n => .route μ' p' k' (.headEdge n))
    (some (zp,nextLaunch μ' p' k')) j e (.route μ p k (.headEdge i)) hf
  · obtain ⟨he,hg⟩ := hin
    by_cases hz : j.val = 0
    · simp [hz] at hg
    · simp only [hz,↓reduceIte,Label.route.injEq,RoutePort.headEdge.injEq] at hg
      obtain ⟨hμ,hp,hk,hi⟩ := hg
      exact ⟨hμ,hp,hk,Or.inl ⟨by omega,hi,he⟩⟩
  · obtain ⟨hn,he,hg⟩ := hout
    simp only [Label.route.injEq,RoutePort.headEdge.injEq] at hg
    obtain ⟨hμ,hp,hk,hi⟩ := hg
    exact ⟨hμ,hp,hk,Or.inr ⟨hn,hi,by simpa [headOutgoing,hn] using he⟩⟩
  · simp [nextLaunch] at hfinal

/-- The opposite receiving face excludes the source sender itself. -/
theorem headEdge_receiver_eq (μ μ' : Mode) (p p' : Parity) (k k' : DKey)
    (i : Fin (headPoints (-1) 0).length) (hi : i.val+1 < (headPoints (-1) 0).length)
    (j : Fin (headPoints (-1) 0).length)
    (hf : headTile μ' p' k' (nextLaunch μ' p' k') (-1) 0 j (headOutgoing i).opposite =
      some (.route μ p k (.headEdge i.val))) :
    headTile μ' p' k' (nextLaunch μ' p' k') (-1) 0 j =
      headTile μ p k (nextLaunch μ p k) (-1) 0 ⟨i.val+1,hi⟩ := by
  obtain ⟨hμ,hp,hk,hin | hout⟩ := headEdge_face_source μ μ' p p' k k' i.val j _ hf
  · subst μ'; subst p'; subst k'
    have hj : j = ⟨i.val+1,hi⟩ := by apply Fin.ext; change j.val = i.val+1; omega
    subst j
    rfl
  · subst μ'; subst p'; subst k'
    have hj : j = i := Fin.ext hout.2.1
    subst j
    exact False.elim (Direction.opposite_ne_self _ hout.2.2)

/-- All other source route roles have disjoint keyed port tags. -/
theorem role_headEdge_receiver_eq (μ μ' : Mode) (p p' : Parity) (k k' : DKey)
    (i : Fin (headPoints (-1) 0).length) (hi : i.val+1 < (headPoints (-1) 0).length)
    (r : Role k')
    (hf : roleTile μ' p' k' r (headOutgoing i).opposite =
      some (.route μ p k (.headEdge i.val))) :
    roleTile μ' p' k' r = headTile μ p k (nextLaunch μ p k) (-1) 0 ⟨i.val+1,hi⟩ := by
  cases r with
  | head h j => exact headEdge_receiver_eq μ μ' p p' k k' i hi j hf
  | «prefix» j =>
    apply False.elim
    apply serialTile_ne_face (prefixPoints 31 0 k') (31,1,0)
      (.resetStart μ' p' (.live k')) (prefixEdge μ' p' k')
      (prefixFinal μ' p' k') j (.route μ p k (.headEdge i.val))
      (headOutgoing i).opposite (by simp)
      (by intro n; cases k' <;> simp [prefixEdge]) ?_ hf
    intro d l hfinal hd
    cases k' with
    | idle ph => simp [prefixFinal] at hfinal; cases hfinal; subst l; simp
    | deposit ph bit first final =>
      cases final <;> simp [prefixFinal] at hfinal <;> cases hfinal <;> subst l <;> simp
    | dormant => simp [prefixFinal] at hfinal
  | lowerFirst h j =>
    apply False.elim
    apply serialTile_ne_face (lowerPoints 31 0 true) (31,8,5)
      (.route μ' p' k' (.lowerStart true)) (fun n => .route μ' p' k' (.lowerEdge true n))
      (some (xm,.west (Tile.Construction.Passes.Delay.West.label μ' p' k' .entrance))) j
      (.route μ p k (.headEdge i.val)) (headOutgoing i).opposite
      (by simp) (by intro n; simp) ?_ hf
    intro d l hf hd; cases hf; simp
  | lowerMiddle h j =>
    apply False.elim
    apply serialTile_ne_face (lowerPoints 31 0 false) (31,8,5)
      (.route μ' p' k' (.lowerStart false)) (fun n => .route μ' p' k' (.lowerEdge false n))
      (some (xm,.west (Tile.Construction.Passes.Delay.West.label μ' p' k' .entrance))) j
      (.route μ p k (.headEdge i.val)) (headOutgoing i).opposite
      (by simp) (by intro n; simp) ?_ hf
    intro d l hf hd; cases hf; simp
  | tailFork h =>
    simp only [roleTile,tailForkTile] at hf
    split_ifs at hf <;> simp_all
  | middleFork h =>
    simp only [roleTile,middleForkTile] at hf
    split_ifs at hf <;> simp_all
  | west h j =>
    simp only [roleTile,westTile,Tile.Construction.Passes.Delay.West.westTile] at hf
    split_ifs at hf <;> simp_all

/-- Every actual continuing key has exactly the next head tile in the full
DELAY operational fibre. This consumes station and all-role exclusions. -/
theorem delayFamily_headEdge_fibre (μ : Mode) (p : Parity) (s : DState)
    (hs : Tile.Construction.Passes.Delay.West.continuing (keyOf s) = true)
    (i : Fin (headPoints (-1) 0).length) (hi : i.val+1 < (headPoints (-1) 0).length) :
    delayFamily.fibre (headOutgoing i).opposite (some (.route μ p (keyOf s) (.headEdge i.val))) =
      {headTile μ p (keyOf s) (nextLaunch μ p (keyOf s)) (-1) 0 ⟨i.val+1,hi⟩} := by
  apply delayFamily_fibre_singleton
  · exact fun t ht => stationFamily_noRoute _ μ p (keyOf s) (.headEdge i.val) t ht
  · intro μ' p' k' r hf
    exact role_headEdge_receiver_eq μ μ' p p' (keyOf s) k' i hi r hf
  · have hlive : (keyOf s).live = true := by
      cases hk : keyOf s <;> simp_all [Tile.Construction.Passes.Delay.West.continuing,DKey.live]
    exact Tile.Construction.Family.Family.gen_mem_stock routeFamily
        ⟨(μ,p,⟨s,hlive⟩),.head hs ⟨i.val+1,hi⟩⟩
  · rw [← (head_internal_geometry i hi).2]
    simpa [headTile,headIncoming] using serialTile_incoming_face (headPoints (-1) 0)
      (-1,8,5) (.route μ p (keyOf s) .upperStart)
      (fun n => .route μ p (keyOf s) (.headEdge n))
      (some (zp,nextLaunch μ p (keyOf s))) ⟨i.val+1,hi⟩

end Tile.Construction.Passes.Delay.HeadReceivers



end

-- source: Tile.Construction.Passes.Delay.PrefixAdjacency
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.PrefixAdjacency

open Tile.Construction.Passes.Fan.StructuralGuide

open Tile.Construction.Passes.Delay.PrefixGeometry

/-- Successive values of an indexed unit walk form a chain, including its
zeroth point. This is independent of how long the interpolation runs. -/
theorem indexed_chain (f : Nat → Pt) (n : Nat)
    (hstep : ∀ i, i < n → Adjacent (f i) (f (i+1))) :
    List.IsChain Adjacent (f 0 :: (List.range n).map (fun i => f (i+1))) := by
  have h : List.IsChain Adjacent ((List.range (n+1)).map f) := by
    apply List.isChain_iff_getElem.mpr
    intro i hi
    simp only [List.length_map, List.length_range] at hi
    simp only [List.getElem_map, List.getElem_range]
    exact hstep i (by omega)
  simpa only [List.range_succ_eq_map, List.map_cons, List.map_map,
    Function.comp_def, Nat.succ_eq_add_one] using h

theorem x_chain (a : Pt) (e : Int) (he : e = 1 ∨ e = -1) (n : Nat) :
    List.IsChain Adjacent
      (a :: (List.range n).map (fun i => (a.1+e*((i+1 : Nat):Int),a.2.1,a.2.2))) := by
  have h := indexed_chain (fun i => (a.1+e*(i:Int),a.2.1,a.2.2)) n (by
    intro i hi
    rcases he with rfl | rfl <;> simp [Adjacent] <;> omega)
  simpa using h

theorem y_chain (a : Pt) (e : Int) (he : e = 1 ∨ e = -1) (n : Nat) :
    List.IsChain Adjacent
      (a :: (List.range n).map (fun i => (a.1,a.2.1+e*((i+1 : Nat):Int),a.2.2))) := by
  have h := indexed_chain (fun i => (a.1,a.2.1+e*(i:Int),a.2.2)) n (by
    intro i hi
    rcases he with rfl | rfl <;> simp [Adjacent] <;> omega)
  simpa using h

theorem z_chain (a : Pt) (e : Int) (he : e = 1 ∨ e = -1) (n : Nat) :
    List.IsChain Adjacent
      (a :: (List.range n).map (fun i => (a.1,a.2.1,a.2.2+e*((i+1 : Nat):Int)))) := by
  have h := indexed_chain (fun i => (a.1,a.2.1,a.2.2+e*(i:Int))) n (by
    intro i hi
    rcases he with rfl | rfl <;> simp [Adjacent] <;> omega)
  simpa using h

/-- Every source axis interpolation is a unit walk from its source. -/
theorem axisSegment_chain (a b : Pt) : List.IsChain Adjacent (a :: axisSegment a b) := by
  simp only [axisSegment]
  split
  · exact x_chain a _ (by split_ifs <;> simp) _
  · split
    · exact y_chain a _ (by split_ifs <;> simp) _
    · exact z_chain a _ (by split_ifs <;> simp) _

/-- A finite indexed line ends at its final index. -/
theorem indexed_last (f : Nat → Pt) (n : Nat) :
    (f 0 :: (List.range n).map (fun i => f (i+1))).getLast? = some (f n) := by
  have h : f 0 :: (List.range n).map (fun i => f (i+1)) =
      (List.range (n+1)).map f := by
    simp [List.range_succ_eq_map, List.map_map, Function.comp_def]
  rw [h]
  simp [List.getLast?_map, List.getLast?_range]

/-- Signed interpolation traverses the entire endpoint difference. -/
theorem step_endpoint (a b : Int) :
    a + (if 0 < b-a then 1 else -1) * ((b-a).natAbs : Int) = b := by
  by_cases hp : 0 < b-a
  · rw [if_pos hp, one_mul, Int.natAbs_of_nonneg (by omega)]
    omega
  · rw [if_neg hp, neg_one_mul, ← Int.natAbs_neg,
      Int.natAbs_of_nonneg (by omega)]
    omega

/-- Unlike arbitrary corner pairs, aligned corners interpolate to their
stated destination; this is the seam condition for polyline composition. -/
theorem axisSegment_last (a b : Pt) (ha : Aligned a b) :
    (a :: axisSegment a b).getLast? = some b := by
  simp only [axisSegment, bne_iff_ne]
  split
  next hx =>
    have hy : a.2.1 = b.2.1 := by unfold Aligned at ha; omega
    have hz : a.2.2 = b.2.2 := by unfold Aligned at ha; omega
    have h := indexed_last
      (fun i => (a.1+(if 0 < b.1-a.1 then 1 else -1)*(i:Int),a.2.1,a.2.2))
      (b.1-a.1).natAbs
    simp only [Nat.cast_zero, mul_zero, add_zero, Prod.eta] at h
    rw [step_endpoint] at h
    have hrest : a.2 = b.2 := Prod.ext hy hz
    simpa only [hrest, Prod.eta] using h
  next hx =>
    split
    next hy =>
      have hx0 : a.1 = b.1 := by omega
      have hz : a.2.2 = b.2.2 := by unfold Aligned at ha; omega
      have h := indexed_last
        (fun i => (a.1,a.2.1+(if 0 < b.2.1-a.2.1 then 1 else -1)*(i:Int),a.2.2))
        (b.2.1-a.2.1).natAbs
      simp only [Nat.cast_zero, mul_zero, add_zero, Prod.eta] at h
      rw [step_endpoint] at h
      simpa only [hx0, hz, Prod.eta] using h
    next hy =>
      have hx0 : a.1 = b.1 := by omega
      have hy0 : a.2.1 = b.2.1 := by omega
      have h := indexed_last
        (fun i => (a.1,a.2.1,a.2.2+(if 0 < b.2.2-a.2.2 then 1 else -1)*(i:Int)))
        (b.2.2-a.2.2).natAbs
      simp only [Nat.cast_zero, mul_zero, add_zero, Prod.eta] at h
      rw [step_endpoint] at h
      simpa only [hx0, hy0, Prod.eta] using h

theorem polyline_cons_head (a : Pt) (xs : List Pt) :
    polyline (a :: xs) = a :: (polyline (a :: xs)).tail := by
  cases xs <;> simp [polyline, List.cons_append]

/-- Alignment at source corners makes the concatenation of their axis
interpolations a unit walk. Shared segment endpoints are included only once. -/
theorem polyline_chain (xs : List Pt) (h : List.IsChain Aligned xs) :
    List.IsChain Adjacent (polyline xs) := by
  induction xs with
  | nil => exact .nil
  | cons a xs ih =>
    cases xs with
    | nil => exact .singleton a
    | cons b rest =>
      obtain ⟨hab, hr⟩ := List.isChain_cons_cons.mp h
      obtain ⟨pre, hp⟩ := List.getLast?_eq_some_iff.mp (axisSegment_last a b hab)
      change List.IsChain Adjacent ((a :: axisSegment a b) ++ (polyline (b :: rest)).drop 1)
      rw [hp, List.append_assoc, List.singleton_append, List.drop_one]
      apply List.isChain_split.mpr
      constructor
      · rw [← hp]
        exact axisSegment_chain a b
      · rw [← polyline_cons_head]
        exact ih hr

theorem head_tail_last (b : Pt) (xs : List Pt) (h : xs.head? = some b) :
    ((xs.drop 1).getLast?).or (some b) = xs.getLast? := by
  cases xs with
  | nil => simp at h
  | cons a rest =>
    simp only [List.head?_cons, Option.some.injEq] at h
    subst a
    cases rest <;> rfl

/-- Aligned interpolation preserves the last source corner. -/
theorem polyline_last (xs : List Pt) (h : List.IsChain Aligned xs) :
    (polyline xs).getLast? = xs.getLast? := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    cases xs with
    | nil => rfl
    | cons b rest =>
      obtain ⟨hab, hr⟩ := List.isChain_cons_cons.mp h
      change ((a :: axisSegment a b) ++ (polyline (b :: rest)).drop 1).getLast? = _
      rw [List.getLast?_append, axisSegment_last a b hab,
        head_tail_last b (polyline (b :: rest)) (by cases rest <;> rfl)]
      simpa only [List.getLast?_cons_cons] using ih hr

/-- A nonfinal excursion's symbolic corners are aligned, including the
optional first-pass detour. No held-bit cases are needed. -/
theorem continuing_aligned (v : Int) (bit first : Bool) :
    List.IsChain Aligned (Tile.Construction.Passes.Delay.StructuralRouteGeometry.excursionCorners 31
        0 v bit first false) := by
  by_cases hf : first = true
  · simp [Tile.Construction.Passes.Delay.StructuralRouteGeometry.excursionCorners, hf,
      List.isChain_cons_cons, Aligned]
  · simp [Tile.Construction.Passes.Delay.StructuralRouteGeometry.excursionCorners, hf,
      List.isChain_cons_cons, Aligned]

/-- The nonfinal excursion joins the common reset tail at its height-one
endpoint; dropping the shared endpoint preserves unit adjacency. -/
theorem continuing_chain (v : Int) (bit first : Bool) :
    List.IsChain Adjacent
      (polyline (Tile.Construction.Passes.Delay.StructuralRouteGeometry.excursionCorners 31 0 v bit
          first false) ++
       (Tile.Construction.Passes.Delay.StructuralRouteGeometry.tailPoints 31 0 true).drop 1) := by
  have he := polyline_chain _ (continuing_aligned v bit first)
  have ht : List.IsChain Adjacent (Tile.Construction.Passes.Delay.StructuralRouteGeometry.tailPoints
      31 0 true) := by
    apply polyline_chain
    simp [List.isChain_cons_cons, Aligned]
  apply he.append (ht.drop 1)
  have hl := polyline_last _ (continuing_aligned v bit first)
  have hc : (Tile.Construction.Passes.Delay.StructuralRouteGeometry.excursionCorners 31 0 v bit
      first false).getLast? =
      some (31,2,1) := by
    by_cases hf : first = true <;>
      simp [Tile.Construction.Passes.Delay.StructuralRouteGeometry.excursionCorners, hf]
  rw [hc] at hl
  rw [hl]
  intro x hx y hy
  have hx' : (31,2,1) = x := by simpa using hx
  have hy' : (31,2,2) = y := by
    simpa [Tile.Construction.Passes.Delay.StructuralRouteGeometry.tailPoints, polyline, axisSegment,
        List.range_succ_eq_map] using hy
  subst x; subst y
  norm_num [Adjacent]

/-- The source final excursion has aligned corners at every symbolic
deposit height. No phase or height is specialized. -/
theorem final_excursion_chain (v : Int) :
    List.IsChain Adjacent
      (polyline (Tile.Construction.Passes.Delay.StructuralRouteGeometry.excursionCorners 31 0 v true
          false true)) := by
  apply polyline_chain
  simp [Tile.Construction.Passes.Delay.StructuralRouteGeometry.excursionCorners,
      List.isChain_cons_cons, Aligned]

/-- A unit coordinate edge has the expected physical neighbor and the
opposite receiving face. This connects symbolic walks to route checking. -/
theorem adjacent_geometry (a b : Pt) (h : Adjacent a b) :
    Tile.ATAM.nbr (Tile.Construction.Passes.Delay.StageGeometry.pointPosition a) (toward a b) =
      Tile.Construction.Passes.Delay.StageGeometry.pointPosition b ∧
    toward b a = (toward a b).opposite := by
  rcases a with ⟨ax,ay,az⟩
  rcases b with ⟨bx,byy,bz⟩
  simp only [Adjacent, Prod.mk.injEq] at h
  rcases h with ⟨⟨hy,hz⟩,hx | hx⟩ | ⟨hx,hz,hy | hy⟩ | ⟨hx,hy,hz | hz⟩
  all_goals subst_vars
  all_goals simp only [toward]
  all_goals split_ifs <;> try omega
  all_goals constructor
  all_goals first
  | (ext i
     fin_cases i <;>
       simp (disch := omega) [toward, Tile.Construction.Passes.Delay.StageGeometry.pointPosition,
         Tile.Checker.TreeStock.pos, Tile.ATAM.nbr,
         Tile.Geometry.Position.translate, Tile.Geometry.Direction.step,
         Tile.Checker.TreeStock.xp, Tile.Checker.TreeStock.xm,
         Tile.Checker.TreeStock.yp, Tile.Checker.TreeStock.ym,
         Tile.Checker.TreeStock.zp, Tile.Checker.TreeStock.zm,
         Tile.Geometry.AxisSign.coefficient] <;> omega)
  | (simp (disch := omega) [toward, Tile.Geometry.Direction.opposite,
       Tile.Checker.TreeStock.xp, Tile.Checker.TreeStock.xm,
       Tile.Checker.TreeStock.yp, Tile.Checker.TreeStock.ym,
       Tile.Checker.TreeStock.zp, Tile.Checker.TreeStock.zm,
       Tile.Geometry.AxisSign.opposite])

/-- Every reachable key selects a unit-adjacent prefix. The final-key
invariant removes the only potentially diagonal source corner pair. -/
theorem prefixPoints_chain (s : Tile.Construction.Passes.Delay.Control.DState) :
    List.IsChain Adjacent
      (Tile.Construction.Passes.Delay.StructuralRouteGeometry.prefixPoints 31 0
          (Tile.Construction.Passes.Delay.Control.keyOf s)) := by
  cases hk : Tile.Construction.Passes.Delay.Control.keyOf s with
  | dormant => exact .nil
  | idle ph =>
    apply polyline_chain
    simp [List.isChain_cons_cons, Aligned]
  | deposit ph bit first final =>
    have hc := Tile.Construction.Passes.Delay.StageGeometry.keyOf_deposit_conditions s ph bit first
        final hk
    by_cases hf : final = true
    · obtain ⟨hb,hfirst⟩ := hc.2.2.2 hf
      subst final; subst bit; subst first
      simpa only [Tile.Construction.Passes.Delay.StructuralRouteGeometry.prefixPoints, ↓reduceIte,
        Tile.Construction.Passes.Delay.StructuralRouteGeometry.excursionPoints,
            polyline_cleanCorners] using
          final_excursion_chain
              (Tile.Construction.Passes.Delay.StructuralRouteGeometry.depositOffset ph)
    · have hf' : final = false := Bool.eq_false_iff.mpr hf
      subst final
      simpa only [Tile.Construction.Passes.Delay.StructuralRouteGeometry.prefixPoints,
          Bool.false_eq_true, ↓reduceIte,
        Tile.Construction.Passes.Delay.StructuralRouteGeometry.excursionPoints,
            polyline_cleanCorners] using
          continuing_chain (Tile.Construction.Passes.Delay.StructuralRouteGeometry.depositOffset ph)
              bit first

end Tile.Construction.Passes.Delay.PrefixAdjacency



end

-- source: Tile.Construction.Family.F0
section

set_option autoImplicit false

namespace Tile.Construction.Family.F0

open Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Family.F0TaggedCore

theorem tagged_stock :
    taggedFamily.stock =
      Tile.Construction.Family.F0Four.family.stock ∪ tdnTagged.stock := by
  simp [taggedFamily, Tile.Construction.Family.Family.stock_union]

/-- The original source-frame image is retained as a separate API. -/
theorem stock_baseFamily (j : Fin 4) :
    (baseFamily j).stock =
      (taggedFamily.stock.image
          ((FrameAction.standard String).rotateTile j)).image
        (Tile.ATAM.GlueLift.liftTile render) := by
  rw [baseFamily, Tile.Construction.Family.Family.stock_lift,
      Tile.Construction.Family.Family.stock_frame]

/-- Membership in an unextended source frame is exactly its generator image. -/
theorem mem_stock_baseFamily_iff (j : Fin 4) (t : PhysicalTile 3 String) :
    t ∈ (baseFamily j).stock ↔
      ∃ s ∈ taggedFamily.stock,
        Tile.ATAM.GlueLift.liftTile render
          ((FrameAction.standard String).rotateTile j s) = t := by
  rw [stock_baseFamily]
  simp only [Finset.mem_image]
  constructor
  · rintro ⟨u, ⟨s, hs, hsu⟩, hut⟩
    subst u
    exact ⟨s, hs, hut⟩
  · rintro ⟨s, hs, hst⟩
    exact ⟨_, ⟨s, hs, rfl⟩, hst⟩

/-- The family is the base frame on every frame. -/
theorem family_eq_base (j : Fin 4) : family j = baseFamily j := rfl

end Tile.Construction.Family.F0



end

-- source: Tile.Construction.Passes.Delay.PrefixReceivers
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.PrefixReceivers

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.Control Tile.Construction.Passes.Delay.Core

open Tile.Construction.Passes.Delay.StructuralRouteGeometry

open Tile.Construction.Passes.Delay.StructuralRoutePrefix

open Tile.Construction.Passes.Delay.StructuralRouteContinuation

open Tile.Construction.Passes.Delay.StructuralRouteRoles

open Tile.Construction.Passes.Delay.SerialClassifier

open Tile.Construction.Passes.Delay.StructuralSerialReceivers

/-- An internal source label retains mode, parity, complete key and index. -/
theorem prefixEdge_injective (μ μ' : Mode) (p p' : Parity) (k k' : DKey) (i j : Nat)
    (h : prefixEdge μ' p' k' j = prefixEdge μ p k i) :
    μ' = μ ∧ p' = p ∧ k' = k ∧ j = i := by
  cases k <;> cases k' <;> simp_all [prefixEdge]

/-- The source serial classifier gives the preceding input or current
output index. Reset and final output labels cannot be internal edges. -/
theorem prefixEdge_face_source (μ μ' : Mode) (p p' : Parity) (k k' : DKey)
    (i : Nat) (j : Fin (prefixPoints 31 0 k').length) (e : Direction 3)
    (hf : prefixTile μ' p' k' 31 0 j e = some (prefixEdge μ p k i)) :
    μ' = μ ∧ p' = p ∧ k' = k ∧
      ((0 < j.val ∧ j.val-1 = i ∧ e = prefixIncoming k' j) ∨
       (j.val+1 < (prefixPoints 31 0 k').length ∧ j.val = i ∧ e = prefixOutgoing k' j)) := by
  obtain hin | hout | hfinal := serialTile_face_cases
    (prefixPoints 31 0 k') (31,1,0) (.resetStart μ' p' (.live k'))
    (prefixEdge μ' p' k') (prefixFinal μ' p' k') j e (prefixEdge μ p k i) hf
  · obtain ⟨he,hg⟩ := hin
    by_cases hz : j.val = 0
    · cases k <;> simp [hz,prefixEdge] at hg
    · simp only [hz,↓reduceIte] at hg
      obtain ⟨hμ,hp,hk,hi⟩ := prefixEdge_injective μ μ' p p' k k' i _ hg
      exact ⟨hμ,hp,hk,Or.inl ⟨by omega,hi,he⟩⟩
  · obtain ⟨hn,he,hg⟩ := hout
    obtain ⟨hμ,hp,hk,hi⟩ := prefixEdge_injective μ μ' p p' k k' i _ hg
    exact ⟨hμ,hp,hk,Or.inr ⟨hn,hi,by simpa [prefixOutgoing,hn] using he⟩⟩
  · cases k' with
    | idle ph => cases k <;> simp [prefixFinal,prefixEdge] at hfinal
    | deposit ph bit first final =>
      cases final <;> cases k <;> simp [prefixFinal,prefixEdge] at hfinal
    | dormant => simp [prefixFinal] at hfinal

/-- At the opposite face the emitting tile cannot be the receiver. -/
theorem prefixEdge_receiver_eq (μ μ' : Mode) (p p' : Parity) (k k' : DKey)
    (i : Fin (prefixPoints 31 0 k).length)
    (hi : i.val+1 < (prefixPoints 31 0 k).length)
    (j : Fin (prefixPoints 31 0 k').length)
    (hf : prefixTile μ' p' k' 31 0 j (prefixOutgoing k i).opposite =
      some (prefixEdge μ p k i.val)) :
    prefixTile μ' p' k' 31 0 j = prefixTile μ p k 31 0 ⟨i.val+1,hi⟩ := by
  obtain ⟨hμ,hp,hk,hin | hout⟩ := prefixEdge_face_source μ μ' p p' k k' i.val j _ hf
  · subst μ'; subst p'; subst k'
    have hj : j = ⟨i.val+1,hi⟩ := by apply Fin.ext; change j.val = i.val+1; omega
    subst j; rfl
  · subst μ'; subst p'; subst k'
    have hj : j = i := Fin.ext hout.2.1
    subst j
    exact False.elim (Direction.opposite_ne_self _ hout.2.2)

/-- No other source role carries either serial-prefix edge tag. -/
theorem role_prefixEdge_receiver_eq (μ μ' : Mode) (p p' : Parity) (k k' : DKey)
    (i : Fin (prefixPoints 31 0 k).length)
    (hi : i.val+1 < (prefixPoints 31 0 k).length) (r : Role k')
    (hf : roleTile μ' p' k' r (prefixOutgoing k i).opposite = some (prefixEdge μ p k i.val)) :
    roleTile μ' p' k' r = prefixTile μ p k 31 0 ⟨i.val+1,hi⟩ := by
  cases r with
  | «prefix» j => exact prefixEdge_receiver_eq μ μ' p p' k k' i hi j hf
  | head h j =>
    apply False.elim
    apply serialTile_ne_face (headPoints (-1) 0) (-1,8,5)
      (.route μ' p' k' .upperStart) (fun n => .route μ' p' k' (.headEdge n))
      (some (zp,nextLaunch μ' p' k')) j (prefixEdge μ p k i.val)
      (prefixOutgoing k i).opposite (by cases k <;> simp [prefixEdge])
      (by intro n; cases k <;> simp [prefixEdge]) ?_ hf
    intro d l hfinal hd; cases hfinal
    cases k <;> simp [prefixEdge,nextLaunch]
  | lowerFirst h j =>
    apply False.elim
    apply serialTile_ne_face (lowerPoints 31 0 true) (31,8,5)
      (.route μ' p' k' (.lowerStart true)) (fun n => .route μ' p' k' (.lowerEdge true n))
      (some (xm,.west (Tile.Construction.Passes.Delay.West.label μ' p' k' .entrance))) j
      (prefixEdge μ p k i.val) (prefixOutgoing k i).opposite
      (by cases k <;> simp [prefixEdge]) (by intro n; cases k <;> simp [prefixEdge]) ?_ hf
    intro d l hf hd; cases hf; cases k <;> simp [prefixEdge]
  | lowerMiddle h j =>
    apply False.elim
    apply serialTile_ne_face (lowerPoints 31 0 false) (31,8,5)
      (.route μ' p' k' (.lowerStart false)) (fun n => .route μ' p' k' (.lowerEdge false n))
      (some (xm,.west (Tile.Construction.Passes.Delay.West.label μ' p' k' .entrance))) j
      (prefixEdge μ p k i.val) (prefixOutgoing k i).opposite
      (by cases k <;> simp [prefixEdge]) (by intro n; cases k <;> simp [prefixEdge]) ?_ hf
    intro d l hf hd; cases hf; cases k <;> simp [prefixEdge]
  | tailFork h =>
    simp only [roleTile,tailForkTile] at hf
    split_ifs at hf <;> cases k <;> simp_all [prefixEdge]
  | middleFork h =>
    simp only [roleTile,middleForkTile] at hf
    split_ifs at hf <;> cases k <;> simp_all [prefixEdge]
  | west h j =>
    simp only [roleTile,westTile,Tile.Construction.Passes.Delay.West.westTile] at hf
    split_ifs at hf <;> cases k <;> simp_all [prefixEdge]

/-- The complete DELAY fibre of an internal prefix edge. The supplied
face match is purely source geometry, independent of the inventory. -/
theorem delayFamily_prefixEdge_fibre (μ : Mode) (p : Parity) (s : DState)
    (hlive : (keyOf s).live = true) (i : Fin (prefixPoints 31 0 (keyOf s)).length)
    (hi : i.val+1 < (prefixPoints 31 0 (keyOf s)).length)
    (hmatch : prefixIncoming (keyOf s) ⟨i.val+1,hi⟩ = (prefixOutgoing (keyOf s) i).opposite) :
    Tile.Construction.Passes.Delay.Inventory.delayFamily.fibre (prefixOutgoing (keyOf s) i).opposite
      (some (prefixEdge μ p (keyOf s) i.val)) =
      {prefixTile μ p (keyOf s) 31 0 ⟨i.val+1,hi⟩} := by
  apply Tile.Construction.Passes.Delay.SegmentReceivers.delayFamily_fibre_singleton
  · have hn (k : DKey) (n : Nat) (e : Direction 3) (t : PhysicalTile 3 Label)
        (ht : t ∈ Tile.Construction.Passes.Delay.Station.stationFamily.stock) : t e ≠
            some (prefixEdge μ p k n) := by
      cases k <;> simp only [prefixEdge] <;>
        exact Tile.Construction.Passes.Delay.StructuralWestExclusion.stationFamily_noRoute _ _ _ _ _
            t ht
    exact hn (keyOf s) i.val (prefixOutgoing (keyOf s) i).opposite
  · intro μ' p' k' r hf
    exact role_prefixEdge_receiver_eq μ μ' p p' (keyOf s) k' i hi r hf
  · exact Tile.Construction.Family.Family.gen_mem_stock
      Tile.Construction.Passes.Delay.StructuralRouteRoles.routeFamily
      ⟨(μ,p,⟨s,hlive⟩),.prefix ⟨i.val+1,hi⟩⟩
  · rw [← hmatch]
    simpa [prefixTile,prefixIncoming] using serialTile_incoming_face
      (prefixPoints 31 0 (keyOf s)) (31,1,0) (.resetStart μ p (.live (keyOf s)))
      (prefixEdge μ p (keyOf s)) (prefixFinal μ p (keyOf s)) ⟨i.val+1,hi⟩

end Tile.Construction.Passes.Delay.PrefixReceivers



end

-- source: Tile.Construction.Passes.Delay.PrefixIndexed
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.PrefixIndexed

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Delay.Control Tile.Construction.Passes.Delay.Core

open Tile.Construction.Passes.Delay.StructuralRouteGeometry

open Tile.Construction.Passes.Delay.StructuralRoutePrefix

open Tile.Construction.Passes.Delay.StageGeometry Tile.Construction.Passes.Fan.StructuralGuide

open Tile.Construction.Passes.Delay.PrefixGeometry Tile.Construction.Passes.Delay.PrefixAdjacency

open Tile.Construction.Passes.Delay.PrefixReceivers Tile.Construction.Passes.Delay.IndexedRoute

/-- Consecutive source points have the physical forward edge and opposite input. -/
theorem internal_geometry (s : DState) (i : Fin (count s)) (hi : i.val+1 < count s) :
    nbr (pointPosition (point (prefixPoints 31 0 (keyOf s)) i))
      (prefixOutgoing (keyOf s) i) =
        pointPosition (point (prefixPoints 31 0 (keyOf s)) ⟨i.val+1,hi⟩) ∧
    prefixIncoming (keyOf s) ⟨i.val+1,hi⟩ = (prefixOutgoing (keyOf s) i).opposite := by
  have h := List.isChain_iff_getElem.mp (prefixPoints_chain s) i.val hi
  have hg := adjacent_geometry _ _ h
  simpa [prefixOutgoing,hi,prefixIncoming,prior,point] using hg

end Tile.Construction.Passes.Delay.PrefixIndexed



end

-- source: Tile.Construction.Passes.Delay.StoreRun
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.StoreRun

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock

open Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.Core

open Tile.Construction.Passes.Delay.Store

open Tile.Construction.Passes.Delay.Station

open Tile.Construction.Passes.Delay.Inventory

theorem runY_lt (b w : Bool)
    (i : Fin (northRunCount b w)) :
    sourceStartY b + 1 + (i.val : Int) < sourceStoreY w := by
  have hi := i.isLt
  cases b <;> cases w <;>
    simp [northRunCount, sourceStartY, sourceStoreY] at hi ⊢ <;> omega

theorem runRaw_ne_terminal (p : Parity) (b w : Bool)
    (i : Fin (northRunCount b w)) :
    pos (storeX p) (sourceStartY b + 1 + (i.val : Int)) 2 ≠
      pos (storeX p) (sourceStoreY w) 2 := by
  intro h
  have hy := congrArg (fun q : Position 3 => q 1) h
  have hlt := runY_lt b w i
  simp [pos] at hy
  omega

end Tile.Construction.Passes.Delay.StoreRun



end

-- source: Tile.Construction.Passes.Delay.PassRouteRun
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.PassRouteRun

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock

open Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.Core

open Tile.Construction.Passes.Delay.Store

open Tile.Construction.Passes.Delay.Station

open Tile.Construction.Passes.Delay.StoreRun

open Tile.Construction.Passes.Delay.StoreBridge0

open Tile.Construction.Passes.Delay.StoreRunRoute

open Tile.Construction.Passes.Delay.Reader

open Tile.Construction.Passes.Delay.Return

open Tile.Construction.Passes.Delay.Guide

open Tile.Construction.Passes.Delay.StoreNorth

open Tile.Construction.Passes.Delay.StoreCorner

open Tile.Construction.Passes.Delay.PassRouteNorth

open Tile.Construction.Passes.Delay.StoreBridge

open Tile.Construction.Passes.Delay.StorePrefix

open Tile.Construction.Passes.Delay.ReaderRoute

open Tile.Construction.Passes.Delay.Inventory

theorem expand_start (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    (startMoves μ p s b).flatMap (expandMove μ p s b) =
      startMoves μ p s b := by
  cases hw : (delta s b).1 <;> cases p <;> cases b <;>
    simp [startMoves,expandMove,patchMove,northShift,changedStoreTile,
      storeX,sourceStartY,sourceStoreY,pos,hw]

theorem expand_run (μ : Mode) (p : Parity) (s : DState) (b : Bool)
    (i : Fin (northRunCount b (delta s b).1)) :
    expandMove μ p s b
      (pos (storeX p) (sourceStartY b + 1 + (i.val : Int)) 2,
        northRunTile μ p s b i) = [runMove μ p s b i] := by
  have hb := runRaw_ne_terminal p b (delta s b).1 i
  simp [expandMove,patchMove,runMove,hb]

theorem expand_terminal (μ : Mode) (p : Parity)
    (s : DState) (b : Bool) :
    (if p == .odd then oddTerminal μ p s b else evenTerminal μ p s b).flatMap
      (expandMove μ p s b) =
        storeBridge μ p s b :: terminalMoves μ p s b := by
  cases p <;>
    simp [terminalMoves,evenTerminal,oddTerminal,expandMove,
      storeX,pos]

theorem nativeStore_decomposition (μ : Mode) (p : Parity)
    (s : DState) (b : Bool) :
    nativeStorePiece μ p s b = startMoves μ p s b ++
      ((List.finRange (northRunCount b (delta s b).1)).map
        (runMove μ p s b)) ++
      storeBridge μ p s b :: terminalMoves μ p s b := by
  change ((startMoves μ p s b ++
      (List.finRange (northRunCount b (delta s b).1)).map
        (fun i => (pos (storeX p)
            (sourceStartY b + 1 + (i.val : Int)) 2,
          northRunTile μ p s b i))) ++
      (if p == .odd then oddTerminal μ p s b else evenTerminal μ p s b)).flatMap
      (expandMove μ p s b) = _
  rw [List.flatMap_append,List.flatMap_append,expand_start,expand_terminal]
  congr 1
  apply congrArg (List.append (startMoves μ p s b))
  simp only [List.flatMap_map]
  simp_rw [expand_run]
  generalize (List.finRange (northRunCount b (delta s b).1)) = xs
  induction xs with
  | nil => rfl
  | cons a xs ih => simp [List.flatMap_cons,ih]

/-- Exact source-order expansion of the typed driver's actual template.
The store run and inserted bridge are the same moves checked by RouteOK. -/
theorem driver_template_decomposition (μ : Mode) (p : Parity)
    (s : DState) (b : Bool) :
    (Tile.Construction.Passes.Delay.Driver.driver μ p).template s b =
      readerPiece μ p s b ++ startMoves μ p s b ++
      ((List.finRange (northRunCount b (delta s b).1)).map
        (runMove μ p s b)) ++
      storeBridge μ p s b :: terminalMoves μ p s b ++
      nativeReturnPiece μ p s b ++
      guidePiece μ p (delta s b).2 ++
      [(pos 31 1 0,forkTile μ p s b)] := by
  simp only [Tile.Construction.Passes.Delay.Driver.driver,
      Tile.Construction.Passes.Delay.Driver.localMoves,
    stationPiece,nativeStationPiece,nativeStore_decomposition]
  simp only [List.append_assoc]

/-- The common reader/store prefix is exactly the source reader and start list. -/
theorem start_eq_cornerPrefix (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    readerPiece μ p s b ++ startMoves μ p s b = readerCornerPrefix μ p s b := by
  cases p <;>
    simp [readerCornerPrefix,readerBridgePrefix,readerRisePrefix,startMoves,
      oddReaderStorePrefix,readerStoreRoute,readerPiece,storeX,List.append_assoc]

end Tile.Construction.Passes.Delay.PassRouteRun



end

-- source: Tile.Construction.FrameZero.ApexSeamCatalog
section

set_option autoImplicit false

namespace Tile.Construction.FrameZero.ApexSeamRepair

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Prefix.ProbeTailForkReplacementDesign

/-- Repaired receiver fibres, from the old ones. -/
theorem mem_seamFibre_iff (I : Tile.Construction.Family.Inventory String)
    (hold : ∀ j p, j ≠ 2 → oldFork j p ∈ I.stock) (e : Direction 3) (g : GluePort String)
    (t : PhysicalTile 3 String) :
    t ∈ (mapInventory seamRepairAll I).fibre e g ↔
      (t ∈ I.fibre e g ∧ ¬ Delete6 t) ∨ ∃ j p, j ≠ 2 ∧ t = seamFork j p ∧ seamFork j p e = g := by
  rw [Tile.Construction.Family.Inventory.mem_fibre, mem_seamStock_iff I hold,
      Tile.Construction.Family.Inventory.mem_fibre]
  constructor
  · rintro ⟨(⟨ht, hd⟩ | ⟨j, p, hj, rfl⟩), he⟩
    · exact Or.inl ⟨⟨ht, he⟩, hd⟩
    · exact Or.inr ⟨j, p, hj, rfl, he⟩
  · rintro (⟨⟨ht, he⟩, hd⟩ | ⟨j, p, hj, rfl, he⟩)
    · exact ⟨Or.inl ⟨ht, hd⟩, he⟩
    · exact ⟨Or.inr ⟨j, p, hj, rfl⟩, he⟩

/-- **Fibre transfer.** A fibre whose label no old or seam key carries on that face is unchanged.
This is how every existing census over other labels carries over to the repaired catalog. -/
theorem seamFibre_eq_of_faces (I : Tile.Construction.Family.Inventory String)
    (hold : ∀ j p, j ≠ 2 → oldFork j p ∈ I.stock) (e : Direction 3) (g : GluePort String)
    (hof : ∀ j p, j ≠ 2 → oldFork j p e ≠ g) (hsf : ∀ j p, j ≠ 2 → seamFork j p e ≠ g) :
    (mapInventory seamRepairAll I).fibre e g = I.fibre e g := by
  ext t
  rw [mem_seamFibre_iff I hold]
  constructor
  · rintro (⟨ht, -⟩ | ⟨j, p, hj, -, he⟩)
    · exact ht
    · exact absurd he (hsf j p hj)
  · intro ht
    refine Or.inl ⟨ht, fun hd => ?_⟩
    obtain ⟨j, p, hj, rfl⟩ := (delete6_iff t).mp hd
    exact hof j p hj (Tile.Construction.Family.Inventory.mem_fibre.mp ht).2

end Tile.Construction.FrameZero.ApexSeamRepair



end

-- source: Tile.Construction.Passes.Delay.ReturnBridge
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.ReturnBridge

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock

open Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.Core

open Tile.Construction.Passes.Delay.Return

open Tile.Construction.Passes.Delay.Station

open Tile.Construction.Passes.Delay.Inventory

open Tile.Construction.Passes.Delay.ReturnIndexed

open Tile.Construction.Passes.Delay.ReturnReceivers

open Tile.Construction.Passes.Delay.Store

theorem crossing_down_output_dir (p : Parity) (w : Bool)
    (i : Fin (returnPoints p w).length)
    (hc : crossesDown p w i = true) :
    Tile.Construction.Passes.Fan.StructuralGuide.toward
      (returnPoint p w i) (successor p w i) = ym := by
  cases p <;> cases w <;> decide +revert

theorem crossing_in_input_dir (p : Parity) (w : Bool)
    (i : Fin (returnPoints p w).length)
    (hc : crossesIn p w i = true) :
    Tile.Construction.Passes.Fan.StructuralGuide.toward
      (returnPoint p w i) (predecessor p w i) = yp := by
  cases p <;> cases w <;> decide +revert

end Tile.Construction.Passes.Delay.ReturnBridge



end

-- source: Tile.Construction.Passes.Delay.LoRoute
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.LoRoute

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.Core

open Tile.Construction.Passes.Delay.Reader

open Tile.Construction.Passes.Delay.Guide

open Tile.Construction.Passes.Delay.Store

open Tile.Construction.Passes.Delay.Return

open Tile.Construction.Passes.Delay.Station

open Tile.Construction.Passes.Delay.Inventory

open Tile.Construction.Passes.Delay.StructuralRouteGeometry

open Tile.Construction.Passes.Delay.StructuralRoutePrefix

open Tile.Construction.Passes.Delay.StructuralRouteContinuation

open Tile.Construction.Passes.Delay.StructuralRouteRoles

open Tile.Construction.Passes.Delay.StructuralSerialReceivers

open Tile.Construction.Passes.Delay.ReturnIndexed

open Tile.Construction.Passes.Delay.ReturnRoute

theorem oddLoTail_normalized (μ : Mode) (s : DState) (b : Bool) :
    (oddLoTail μ .odd s b).map (fun (q,t) =>
      (q,changedLoTile μ .odd s b q t)) =
      [oddLoMove μ (delta s b).2] := by
  simp only [oddLoTail,List.map_cons,List.map_nil]
  congr 2
  funext e
  simp [changedLoTile,oddLoMove,tile2]
  split_ifs <;> simp_all [xm,xp,zp]

/-- The complete patched source LO list, in source order. -/
theorem loTail_normalized (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    ((if p == .odd then oddLoTail μ p s b else evenLoTail μ p s b).map
      (fun (q,t) => (q,changedLoTile μ p s b q t))) =
    (List.finRange (loCount p)).map (loMove μ p (delta s b).2) := by
  set_option backward.isDefEq.respectTransparency false in
    cases p <;> simp [loCount,evenLoTail,oddLoTail,List.finRange_succ,List.map_cons,List.map_nil,
        loMove]
    all_goals repeat' apply And.intro
    all_goals funext e <;>
      simp [changedLoTile,tile2,pos] <;> split_ifs <;> simp_all [xm,xp,zp]

open Tile.Construction.Passes.Delay.PassRouteRun

open Tile.Construction.Passes.Delay.ReaderRoute

open Tile.Construction.Passes.Delay.StorePrefix

open Tile.Construction.Passes.Delay.StoreBridge

open Tile.Construction.Passes.Delay.StoreCorner

end Tile.Construction.Passes.Delay.LoRoute



end

-- source: Tile.Construction.Passes.Delay.ExitReceivers
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.ExitReceivers

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.Core

open Tile.Construction.Passes.Delay.Reader

open Tile.Construction.Passes.Delay.Guide

open Tile.Construction.Passes.Delay.Store

open Tile.Construction.Passes.Delay.Return

open Tile.Construction.Passes.Delay.Station

open Tile.Construction.Passes.Delay.Inventory

open Tile.Construction.Passes.Delay.StructuralRouteGeometry

open Tile.Construction.Passes.Delay.StructuralRoutePrefix

open Tile.Construction.Passes.Delay.StructuralRouteContinuation

open Tile.Construction.Passes.Delay.StructuralRouteRoles

open Tile.Construction.Passes.Delay.StructuralSerialReceivers

open Tile.Construction.Passes.Delay.ReturnIndexed

open Tile.Construction.Passes.Delay.ReturnRoute

open Tile.Construction.Passes.Delay.LoRoute

open Tile.Construction.Passes.Delay.StructuralGuideReceivers

open Tile.Construction.Passes.Delay.GuideEntrance

open Tile.Construction.Passes.Delay.StructuralRouteEntry

theorem exitWireLabel_ne (l g : Tile.Construction.Passes.Delay.Core.Label)
    (hl : isExitWire l = false) (hg : isExitWire g = true) : l ≠ g := by
  intro he
  rw [← he, hl] at hg
  contradiction

theorem exitWireLabel_false {l g : Tile.Construction.Passes.Delay.Core.Label}
    (he : some l = some g) (hl : isExitWire l = false)
    (hg : isExitWire g = true) : False :=
  exitWireLabel_ne l g hl hg (Option.some.inj he)

theorem noExitWire_tile2 (d₁ d₂ : Direction 3)
    (g₁ g₂ : Tile.Construction.Passes.Delay.Core.Label)
    (h₁ : isExitWire g₁ = false) (h₂ : isExitWire g₂ = false) :
    NoExitWire (tile2 d₁ g₁ d₂ g₂) := by
  intro e g hg he
  simp only [tile2] at he
  split_ifs at he <;> simp_all

theorem noExitWire_startTile (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    NoExitWire (startTile μ p s b) := by
  cases p <;> unfold startTile <;> apply noExitWire_tile2 <;> simp [isExitWire]

theorem noExitWire_startSecondTile (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    NoExitWire (startSecondTile μ p s b) := by
  unfold startSecondTile
  apply noExitWire_tile2 <;> simp [isExitWire]

theorem noExitWire_bridgeStartTile (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    NoExitWire (bridgeStartTile μ p s b) := by
  unfold bridgeStartTile
  apply noExitWire_tile2 <;> simp [isExitWire]

theorem noExitWire_northCornerTile (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    NoExitWire (northCornerTile μ p s b) := by
  unfold northCornerTile
  apply noExitWire_tile2 <;> simp [isExitWire]

theorem noExitWire_northRunTile (μ : Mode) (p : Parity) (s : DState) (b : Bool)
    (i : Fin (northRunCount b (delta s b).1)) :
    NoExitWire (northRunTile μ p s b i) := by
  unfold northRunTile
  apply noExitWire_tile2 <;> simp [isExitWire]

theorem noExitWire_evenTerminal (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    ∀ x ∈ evenTerminal μ p s b, NoExitWire x.2 := by
  intro x hx
  simp only [evenTerminal, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl
  all_goals apply noExitWire_tile2 <;> simp [isExitWire]

theorem noExitWire_oddTerminal (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    ∀ x ∈ oddTerminal μ p s b, NoExitWire x.2 := by
  intro x hx
  simp only [oddTerminal, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals apply noExitWire_tile2 <;> simp [isExitWire]

theorem noExitWire_rawStorePiece (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    ∀ x ∈ rawStorePiece μ p s b, NoExitWire x.2 := by
  cases p
  · simp [rawStorePiece, noExitWire_startTile, noExitWire_bridgeStartTile,
      noExitWire_northCornerTile]
    intro a t h
    rcases h with ⟨i, _, rfl⟩ | h
    · exact noExitWire_northRunTile μ .even s b i
    · exact noExitWire_evenTerminal μ .even s b (a, t) h
  · simp [rawStorePiece, noExitWire_startTile, noExitWire_startSecondTile,
      noExitWire_bridgeStartTile, noExitWire_northCornerTile]
    intro a t h
    rcases h with ⟨i, _, rfl⟩ | h
    · exact noExitWire_northRunTile μ .odd s b i
    · exact noExitWire_oddTerminal μ .odd s b (a, t) h

theorem noExitWire_changedStoreTile (μ : Mode) (p : Parity) (s : DState)
    (b : Bool) (q : Position 3) (t : PhysicalTile 3 Tile.Construction.Passes.Delay.Core.Label)
    (ht : NoExitWire t) :
    NoExitWire (changedStoreTile μ p s b q t) := by
  intro e g hg
  intro he
  simp only [changedStoreTile] at he
  split_ifs at he <;> try { exact exitWireLabel_false he rfl hg } <;> try contradiction
  exact ht e g hg he

theorem noExitWire_nativeStorePiece (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    ∀ x ∈ nativeStorePiece μ p s b, NoExitWire x.2 := by
  intro x hx
  simp only [nativeStorePiece] at hx
  obtain ⟨⟨q,t⟩,hraw,hpart⟩ := List.mem_flatMap.mp hx
  have ht : NoExitWire t := noExitWire_rawStorePiece μ p s b (q,t) hraw
  by_cases hbridge : q = pos (storeX p) (sourceStoreY (delta s b).1) 2
  · simp only [hbridge, ↓reduceIte, List.mem_cons, List.not_mem_nil,
      or_false] at hpart
    rcases hpart with rfl | rfl
    · apply noExitWire_tile2 <;> simp [isExitWire]
    · simpa only [hbridge] using noExitWire_changedStoreTile μ p s b q t ht
  · simp only [hbridge, ↓reduceIte, List.mem_cons, List.not_mem_nil,
      or_false] at hpart
    rcases hpart with rfl
    exact noExitWire_changedStoreTile μ p s b q t ht

theorem noExitWire_returnTile (μ : Mode) (p : Parity) (s : DState)
    (b : Bool) (i : Fin (returnPoints p (delta s b).1).length) :
    NoExitWire (returnTile μ p s b i) := by
  intro e g hg
  intro he
  simp only [returnTile] at he
  split_ifs at he <;> first
    | exact exitWireLabel_false he rfl hg
    | contradiction

theorem noExitWire_changedReturnTile (μ : Mode) (p : Parity) (s : DState)
    (b : Bool) (i : Fin (returnPoints p (delta s b).1).length) :
    NoExitWire (changedReturnTile μ p s b i) := by
  intro e g hg
  intro he
  simp only [changedReturnTile] at he
  split_ifs at he <;> try { exact exitWireLabel_false he rfl hg } <;> try contradiction
  exact noExitWire_returnTile μ p s b i e g hg he

theorem noExitWire_nativeReturnPath (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    ∀ x ∈ nativeReturnPath μ p s b, NoExitWire x.2 := by
  intro x hx
  simp only [nativeReturnPath] at hx
  obtain ⟨i, _, hpart⟩ := List.mem_flatMap.mp hx
  by_cases hcross : crossesDown p (delta s b).1 i = true
  · simp only [hcross, ↓reduceIte, List.mem_cons, List.not_mem_nil,
      or_false] at hpart
    rcases hpart with rfl | rfl
    · exact noExitWire_changedReturnTile μ p s b i
    · apply noExitWire_tile2 <;> simp [isExitWire]
  · simp [hcross] at hpart
    rcases hpart with rfl
    exact noExitWire_changedReturnTile μ p s b i

theorem noExitWire_guideTile (μ : Mode) (p : Parity)
    (s : DState) (i : Fin 63) : NoExitWire (guideTile μ p s i) := by
  intro e g hg hf
  simp only [guideTile] at hf
  split_ifs at hf <;> first
    | exact exitWireLabel_false hf rfl hg
    | contradiction

theorem nativeReturn_exit_blank (μ : Mode) (p : Parity)
    (s : DState) (b : Bool) (x : PhysicalMove 3 Label)
    (hx : x ∈ nativeReturnPiece μ p s b) (e : Direction 3)
    (he : e = zm ∨ e = ym) (g : Label) (hg : isExitWire g = true) :
    x.2 e ≠ some g := by
  simp only [nativeReturnPiece,List.mem_append] at hx
  rcases hx with hp | ht
  · exact noExitWire_nativeReturnPath μ p s b x hp e g hg
  · obtain ⟨⟨q,t⟩,hr,rfl⟩ := List.mem_map.mp ht
    cases p <;> simp [evenLoTail,oddLoTail] at hr
    · rcases hr with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
        rcases he with rfl | rfl <;> simp [changedLoTile,tile2,zm,ym,xm,xp,zp]
    · rcases hr with ⟨rfl,rfl⟩
      rcases he with rfl | rfl <;> simp [changedLoTile,tile2,zm,ym,xm,xp,zp]

theorem noExitWire_roleTile (μ : Mode) (p : Parity) (k : DKey)
    (r : Tile.Construction.Passes.Delay.StructuralRouteRoles.Role k)
    (hn : ∀ i, r ≠ .prefix i) (e : Direction 3)
    (he : e = zm ∨ e = ym) (g : Label) (hg : isExitWire g = true) :
    roleTile μ p k r e ≠ some g := by
  have exclude : ∀ l, isExitWire l = false → l ≠ g := by
    intro l hl he
    subst g
    simp_all
  cases r with
  | «prefix» i => exact False.elim (hn i rfl)
  | tailFork h =>
    intro he
    simp only [roleTile, tailForkTile] at he
    split_ifs at he <;> first
    | exact exitWireLabel_false he rfl hg
    | contradiction
  | middleFork h =>
    intro he
    simp only [roleTile, middleForkTile] at he
    split_ifs at he <;> first
    | exact exitWireLabel_false he rfl hg
    | contradiction
  | lowerFirst h i =>
    exact serialTile_ne_face (lowerPoints 31 0 true) (31,8,5)
      (.route μ p k (.lowerStart true)) (fun n => .route μ p k (.lowerEdge true n))
      (some (xm, .west ⟨μ,p,k,.entrance⟩)) i g e
      (exclude _ rfl) (fun _ => exclude _ rfl)
      (by intro d l hf hd; cases hf; exact exclude _ rfl)
  | lowerMiddle h i =>
    exact serialTile_ne_face (lowerPoints 31 0 false) (31,8,5)
      (.route μ p k (.lowerStart false)) (fun n => .route μ p k (.lowerEdge false n))
      (some (xm, .west ⟨μ,p,k,.entrance⟩)) i g e
      (exclude _ rfl) (fun _ => exclude _ rfl)
      (by intro d l hf hd; cases hf; exact exclude _ rfl)
  | west h i =>
    intro he
    simp only [roleTile, Tile.Construction.Passes.Delay.StructuralRouteContinuation.westTile] at he
    cases hw : Tile.Construction.Passes.Delay.West.westTile μ p k i e with
    | none => simp [hw] at he
    | some w =>
      simp only [hw, Option.map_some] at he
      exact exitWireLabel_false he rfl hg
  | head h i =>
    apply serialTile_ne_face (headPoints (-1) 0) (-1,8,5)
      (.route μ p k .upperStart) (fun n => .route μ p k (.headEdge n))
      (some (zp, nextLaunch μ p k)) i g e
    · exact exclude _ rfl
    · intro n; exact exclude _ rfl
    · intro d l hf hd
      cases hf
      rcases he with rfl | rfl <;> simp [zm,ym,zp] at hd

/-- On an exit-receiver face, the complete family reduces to reader roles
or keyed prefix roles. Other station/route sources are excluded structurally. -/
theorem exit_wire_source (t : PhysicalTile 3 Label) (ht : t ∈ delayFamily.stock)
    (e : Direction 3) (he : e = zm ∨ e = ym) (g : Label)
    (hg : isExitWire g = true) (hf : t e = some g) :
    (∃ μ p s b r, t = readerTile μ p s b r) ∨
    (∃ (μ : Mode) (p : Parity) (u : Tile.Construction.Passes.Delay.StructuralRouteRoles.LiveState),
      ∃ i, t = prefixTile μ p (keyOf u.val) 31 0 i) := by
  rcases (mem_delayFamily_stock_iff t).mp ht with hs | hr
  · obtain ⟨μ,p,s,b,q,hq⟩ := (mem_stationFamily_stock_iff t).mp hs
    simp only [stationPiece,nativeStationPiece,List.mem_append,List.mem_singleton] at hq
    rcases hq with (((hr | hs) | ht) | hg₀) | hfork
    · obtain ⟨r,_,heq⟩ := List.mem_map.mp hr
      exact Or.inl ⟨μ,p,s,b,r,(congrArg Prod.snd heq).symm⟩
    · exact False.elim (noExitWire_nativeStorePiece μ p s b (q,t) hs e g hg hf)
    · exact False.elim (nativeReturn_exit_blank μ p s b (q,t) ht e he g hg hf)
    · obtain ⟨i,_,heq⟩ := List.mem_map.mp hg₀
      exact False.elim (noExitWire_guideTile μ p (delta s b).2 i e g hg
        ((congrFun (congrArg Prod.snd heq) e).trans hf))
    · have heq : t = forkTile μ p s b := congrArg Prod.snd hfork
      rw [heq] at hf
      rcases he with rfl | rfl <;> simp [forkTile,zm,ym,xm,zp,yp] at hf
  · obtain ⟨⟨⟨μ,p,u⟩,r⟩,heq⟩ := Tile.Construction.Family.Family.mem_stock.mp hr
    change roleTile μ p (keyOf u.val) r = t at heq
    by_cases hp : ∃ i, r = .prefix i
    · obtain ⟨i,rfl⟩ := hp
      exact Or.inr ⟨μ,p,u,i,heq.symm⟩
    · exact False.elim (noExitWire_roleTile μ p (keyOf u.val) r
        (by intro i hi; exact hp ⟨i,hi⟩) e he g hg ((congrFun heq e).trans hf))

theorem prefix_reset_decode (μ ν : Mode) (p q : Parity)
    (k target : DKey) (i : Fin (prefixPoints 31 0 k).length)
    (e : Direction 3)
    (hf : prefixTile μ p k 31 0 i e = some (.resetStart ν q (.live target))) :
    μ = ν ∧ p = q ∧ k = target ∧ i.val = 0 := by
  by_cases he : e = Tile.Construction.Passes.Fan.StructuralGuide.toward
      (point (prefixPoints 31 0 k) i) (prior (prefixPoints 31 0 k) (31,1,0) i)
  · simp only [prefixTile,serialTile,Int.zero_add] at hf
    simp only [he,↓reduceIte] at hf
    by_cases hz : i.val = 0
    · simp only [hz,↓reduceIte] at hf
      have hh := Label.resetStart.inj (Option.some.inj hf)
      exact ⟨hh.1,hh.2.1,ResetToken.live.inj hh.2.2,hz⟩
    · simp only [hz,↓reduceIte] at hf
      cases k <;> simp [prefixEdge] at hf
  · simp only [prefixTile,serialTile,Int.zero_add] at hf
    simp only [he,↓reduceIte] at hf
    by_cases hi : i.val + 1 < (prefixPoints 31 0 k).length
    · simp only [hi,dite_true] at hf
      split_ifs at hf <;> cases k <;> simp [prefixEdge] at hf
    · simp only [hi,dite_false] at hf
      cases k with
      | idle ph => simp [prefixFinal] at hf
      | dormant => simp [prefixFinal] at hf
      | deposit ph bit first final => cases final <;> simp [prefixFinal] at hf

/-- The driver's live reset head is the first actual keyed prefix tile. -/
theorem headTile_eq_first (μ : Mode) (p : Parity) (next : DState)
    (hlive : (keyOf next).live = true) :
    Tile.Construction.Passes.Delay.Driver.headTile μ p next =
      prefixTile μ p (keyOf next) 31 0 (firstIndex 31 0 (keyOf next) hlive) := by
  have hn := prefixPoints_pos 31 0 (keyOf next) hlive
  have hh : (List.finRange (prefixPoints 31 0 (keyOf next)).length).head? =
      some (firstIndex 31 0 (keyOf next) hlive) := by
    rw [List.head?_eq_getElem?]
    simp [List.finRange,List.getElem?_ofFn,firstIndex,hn]
  simp [Tile.Construction.Passes.Delay.Driver.headTile,prefixPiece,List.head?_map,hh]

/-- A live reset key has exactly its source prefix head as receiver on ym.
This is the complete typed DELAY family, not a route-local inventory. -/
theorem delayFamily_reset_fibre (μ : Mode) (p : Parity) (next : DState)
    (hlive : (keyOf next).live = true) :
    delayFamily.fibre ym (some (.resetStart μ p (.live (keyOf next)))) =
      {Tile.Construction.Passes.Delay.Driver.headTile μ p next} := by
  rw [headTile_eq_first μ p next hlive]
  ext t
  rw [Tile.Construction.Family.Family.mem_fibre]
  constructor
  · rintro ⟨ht,hf⟩
    have hs := exit_wire_source t ht ym (Or.inr rfl) _ rfl hf
    rcases hs with ⟨ν,q,u,b,r,rfl⟩ | ⟨ν,q,u,i,rfl⟩
    · cases r <;> simp only [readerTile] at hf <;>
        split_ifs at hf <;> simp_all
    · obtain ⟨hν,hq,hkey,hi⟩ := prefix_reset_decode ν μ q p
        (keyOf u.val) (keyOf next) i ym hf
      subst ν
      subst q
      apply Finset.mem_singleton.mpr
      have aux : ∀ (k k' : DKey) (h : k = k')
          (i : Fin (prefixPoints 31 0 k).length)
          (j : Fin (prefixPoints 31 0 k').length),
          i.val = j.val → prefixTile μ p k 31 0 i = prefixTile μ p k' 31 0 j := by
        intro k k' h
        subst k'
        intro i j hij
        rw [Fin.ext hij]
      exact aux _ _ hkey i (firstIndex 31 0 (keyOf next) hlive) hi
  · intro ht
    obtain rfl := Finset.mem_singleton.mp ht
    constructor
    · apply (mem_delayFamily_stock_iff _).mpr
      right
      exact Tile.Construction.Family.Family.gen_mem_stock routeFamily
        ⟨(μ,p,⟨next,hlive⟩),.prefix (firstIndex 31 0 (keyOf next) hlive)⟩
    · exact first_prefix_receives μ p (keyOf next) hlive 31 0

end Tile.Construction.Passes.Delay.ExitReceivers



end

-- source: Tile.Construction.Passes.Delay.StationRoute
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.StationRoute

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Delay.Control Tile.Construction.Passes.Delay.Core

open Tile.Construction.Passes.Delay.Reader Tile.Construction.Passes.Delay.ReaderRoute

open Tile.Construction.Passes.Delay.Store Tile.Construction.Passes.Delay.StorePrefix

open Tile.Construction.Passes.Delay.StoreBridge Tile.Construction.Passes.Delay.StoreCorner

open Tile.Construction.Passes.Delay.StoreRun Tile.Construction.Passes.Delay.StoreBridge0

open Tile.Construction.Passes.Delay.PassRouteRun

open Tile.Construction.Passes.Delay.Return Tile.Construction.Passes.Delay.ReturnIndexed

open Tile.Construction.Passes.Delay.ReturnReceivers Tile.Construction.Passes.Delay.ReturnRoute

open Tile.Construction.Passes.Delay.LoRoute Tile.Construction.Passes.Delay.GuideEntrance

open Tile.Construction.Passes.Delay.GuideFork Tile.Construction.Passes.Delay.Guide

open Tile.Construction.Passes.Delay.Station Tile.Construction.Passes.Delay.Inventory

open Tile.Construction.Passes.Delay.Driver (driver readGuard exitGuard)

/-- The composed source phases are exactly the actual driver template. -/
theorem wholeStation_template (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    wholeStation μ p s b = (driver μ p).template s b := by
  rw [driver_template_decomposition,start_eq_cornerPrefix]
  simp only [wholeStation,throughGuide,throughLo,throughReturn,throughTerminal,
    beforeTerminal,nativeReturnPiece]
  rw [loTail_normalized]
  simp [loPiece,forkMove,List.append_assoc]

/-- The actual positioned station is injective before any environment is added. -/
theorem wholeStation_nodup (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    ((wholeStation μ p s b).map Prod.fst).Nodup := by
  rw [wholeStation_template]
  exact Tile.Construction.Passes.Delay.Positions.localMoves_positions_nodup μ p s b

end Tile.Construction.Passes.Delay.StationRoute



end

-- source: Tile.Construction.Passes.Delay.StageJ
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.Stage.J

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Driver Tile.Construction.Probe.CrossBlock

open Tile.Construction.Passes.Delay.Delay Tile.Construction.Passes.Delay.RouteForcing

open Tile.Construction.Passes.Delay.Delay

open Tile.Construction.Passes.Delay.Control Tile.Construction.Passes.Delay.Core

open Tile.Construction.Passes.Delay.StageGeometry Tile.Construction.Passes.Delay.SegmentGeometry

open Tile.Construction.Passes.Delay.StructuralRouteContinuation

open Tile.Construction.Passes.Delay.StructuralRoutePrefix

open Tile.Construction.Passes.Delay.Word (run passStart stageRow passKey)

open Tile.Construction.Passes.Delay.Inventory (delayFamily)

open Tile.Construction.Travel.TdnJ (oneTileSystem)

noncomputable section

theorem refDly_tileSet : refDly.tileSet = delayFamily.stock := rfl

theorem refDly_pos : ∀ g, 0 < refDly.glue.strength g := fun _ => Nat.one_pos

variable {L' : Type} [DecidableEq L']

variable {f : PhysicalTile 3 Label → PhysicalTile 3 L'} {U : System 3 L'}
  {X : PhysicalTile 3 Label → Direction 3 → Prop}

variable (f U) (μ : Mode) (p0 : Parity) (w : List Bool)

variable {f U μ p0 w}

variable (hw : w.head? = some true) (hL : 2 ≤ w.length)

include hw hL

end

end Tile.Construction.Passes.Delay.Stage.J



end

-- source: Tile.Construction.FrameZero.ApexSeamCatalogProduction
section

set_option autoImplicit false

namespace Tile.Construction.FrameZero.ApexSeamRepair

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Prefix.ProbeTailForkReplacementDesign

/-- **Census transfer**: fibres away from the fork faces are unchanged. -/
theorem r5InventorySeam_fibre_eq (e : Direction 3) (g : GluePort String)
    (hof : ∀ j p, j ≠ 2 → oldFork j p e ≠ g) (hsf : ∀ j p, j ≠ 2 → seamFork j p e ≠ g) :
    r5InventorySeam.fibre e g = Tile.Construction.Labels.Inventory.r5Inventory.fibre e g := by
    simpa only [r5InventorySeam] using
      (seamFibre_eq_of_faces Tile.Construction.Labels.Inventory.r5Inventory
        (fun j p _ => oldFork_mem_r5Inventory j p) e g hof hsf)

end Tile.Construction.FrameZero.ApexSeamRepair



end

-- source: Tile.Construction.Passes.Delay.DepositRepairLabels
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.DepositRepairLabels

open Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Delay.Control Tile.Construction.Passes.Delay.SpellingFields

attribute [local irreducible] Tile.Construction.Labels.Inventory.r5Inventory
    Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam

attribute [local irreducible] oldStock oldStrings oldLengths M

theorem old_face_mem (t : PhysicalTile 3 String) (ht : t ∈ oldStock)
    (e : Direction 3) (g : String) (hg : t e = some g) : g ∈ oldStrings := by
  rw [oldStrings]
  apply Finset.mem_biUnion.mpr
  refine ⟨t,ht,Finset.mem_image.mpr ⟨e,Finset.mem_univ _,?_⟩⟩
  simp [hg]

theorem old_length_le (g : String) (hg : g ∈ oldStrings) : g.length ≤ M := by
  rw [M]
  apply Finset.le_sup (f := id)
  rw [oldLengths]
  exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨g,hg,rfl⟩)

theorem freshBase_length (a : Fields) : M+1 ≤ (freshBase a).length := by
  simp only [freshBase,bangs,String.length_append,String.length_ofList,List.length_replicate]
  omega

theorem freshRendered_length (a : Fields) (j : Fin 4) :
    M+1 ≤ (freshRendered a j).length := by
  have h := freshBase_length a
  unfold freshRendered Tile.Construction.Family.F0DelayTagged.render
  split_ifs <;> simp only [String.length_append] <;> omega

/-- Freshness holds against every face label after all old renderers. -/
theorem freshRendered_ne_old (a : Fields) (j : Fin 4) (g : String)
    (hg : g ∈ oldStrings) : freshRendered a j ≠ g := by
  intro he
  have hnew := freshRendered_length a j
  have hold := old_length_le g hg
  rw [he] at hnew
  omega

theorem freshRendered_ne_old_face (a : Fields) (j : Fin 4)
    (t : PhysicalTile 3 String) (ht : t ∈ oldStock) (e : Direction 3)
    (g : String) (hg : t e = some g) : freshRendered a j ≠ g :=
  freshRendered_ne_old a j g (old_face_mem t ht e g hg)

/-- The first at-sign determines the normalized outer frame before any
tuple fields are parsed. This proof permits arbitrary decimal edge indices. -/
theorem render_no_at_injective (a b : String) (j k : Fin 4)
    (ha : '@' ∉ a.toList) (hb : '@' ∉ b.toList)
    (h : Tile.Construction.Family.F0DelayTagged.render (a,j) =
        Tile.Construction.Family.F0DelayTagged.render (b,k)) :
    a = b ∧ j = k := by
  by_cases hj : j.val = 0
  · by_cases hk : k.val = 0
    · refine ⟨by simpa [Tile.Construction.Family.F0DelayTagged.render,hj,hk] using h,
        Fin.ext (by omega)⟩
    · have he : a = b ++ "@F" ++ toString k.val := by
        simpa [Tile.Construction.Family.F0DelayTagged.render,hj,hk] using h
      exfalso
      apply ha
      rw [he]
      simp [String.toList_append]
  · by_cases hk : k.val = 0
    · have he : a ++ "@F" ++ toString j.val = b := by
        simpa [Tile.Construction.Family.F0DelayTagged.render,hj,hk] using h
      exfalso
      apply hb
      rw [← he]
      simp [String.toList_append]
    · have hlit : "@F" = String.singleton '@' ++ "F" := by decide
      have he0 : a ++ "@F" ++ toString j.val = b ++ "@F" ++ toString k.val := by
        simpa only [Tile.Construction.Family.F0DelayTagged.render,if_neg hj,if_neg hk] using h
      rw [hlit] at he0
      have he : a ++ String.singleton '@' ++ ("F" ++ toString j.val) =
          b ++ String.singleton '@' ++ ("F" ++ toString k.val) := by
        simpa only [String.append_assoc] using he0
      obtain ⟨hab,hjk⟩ := string_separator_inj '@' _ _ _ _ ha hb he
      refine ⟨hab,Fin.ext ?_⟩
      exact Nat.repr_injective ((String.append_right_inj "F").mp hjk)

end Tile.Construction.Passes.Delay.DepositRepairLabels



end

-- source: Tile.Construction.Passes.Delay.DepositRepairStock
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.DepositRepairStock

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Fan.StructuralGuide (Pt toward polyline axisSegment)

open Tile.Construction.Passes.Delay.PrefixGeometry (polyline_cleanCorners)

attribute [local irreducible] Tile.Construction.Labels.Inventory.r5Inventory
    Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam

attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStrings
      Tile.Construction.Passes.Delay.DepositRepairLabels.oldLengths
      Tile.Construction.Passes.Delay.DepositRepairLabels.M

attribute [local irreducible] E N

attribute [local irreducible] starInventory

theorem mem_E_iff (t : PhysicalTile 3 String) :
    t ∈ E ↔ ∃ a j i, oldTile a j i = t := by
  rw [E,Tile.Construction.Family.Family.mem_stock]
  constructor
  · rintro ⟨⟨a,j,i⟩,h⟩
    exact ⟨a,j,i,h⟩
  · rintro ⟨a,j,i,h⟩
    exact ⟨⟨a,j,i⟩,h⟩

theorem newTaggedTile_fresh_face (a : Params) (i : Fin (newPoints a).length) :
    ∃ e n, newTaggedTile a i e = some (freshTag a n) := by
  by_cases hz : i.val = 0
  · obtain ⟨rest,hs⟩ := newPoints_start a
    have hn : i.val+1 < (newPoints a).length := by simp [hs,hz]
    have hh : Tile.Construction.Passes.Delay.StructuralRoutePrefix.point (newPoints a) i =
        (31,2,0) := by
      simp [Tile.Construction.Passes.Delay.StructuralRoutePrefix.point,hs,hz]
    have hnxt : Tile.Construction.Passes.Delay.StructuralRoutePrefix.point (newPoints a)
        ⟨i.val+1,hn⟩ = (32,2,0) := by
      simp [Tile.Construction.Passes.Delay.StructuralRoutePrefix.point,hs,hz]
    have hout : newOutput a i = some (xp,freshTag a i.val) := by
      simp only [newOutput,dif_pos hn,hh,hnxt]
      rfl
    have hin : newInputFace a i = ym := by
      simp [newInputFace,hh,Tile.Construction.Passes.Delay.StructuralRoutePrefix.prior,hz,
        Tile.Construction.Passes.Delay.DepositRepairGeometry.producer,toward,ym]
    exact ⟨xp,i.val,by simp [newTaggedTile,serialPort,hin,hout,xp,ym]⟩
  · refine ⟨newInputFace a i,i.val-1,?_⟩
    simp [newTaggedTile,serialPort,newInput,hz]

theorem newTile_fresh_face (a : Params) (j : Fin 4) (i : Fin (newPoints a).length) :
    ∃ e n, newTile a j i e = some (Tile.Construction.Passes.Delay.DepositRepairLabels.freshRendered
        (fields a n) j) := by
  obtain ⟨e,n,he⟩ := newTaggedTile_fresh_face a i
  refine ⟨(Tile.Construction.Family.FrameAction.standard String).rotDir j e,n,?_⟩
  simp only [newTile,renderTile,GlueLift.liftTile_apply,
      Tile.Construction.Family.FrameAction.rotateTile_apply,
    Equiv.symm_apply_apply,he,Option.map_some]
  simp only [freshTag,Tile.Construction.Family.FrameAction.standard_rotLabel,
      Tile.Construction.Family.FrameAction.tagAdd,
    Equiv.coe_fn_mk,zero_add,Tile.Construction.Passes.Delay.DepositRepairLabels.freshRendered]

theorem N_disjoint_oldStock :
    Disjoint N Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock := by
  apply Finset.disjoint_left.mpr
  intro t hn ho
  obtain ⟨a,j,i,rfl⟩ := (mem_N_iff t).mp hn
  obtain ⟨e,n,he⟩ := newTile_fresh_face a j i
  exact Tile.Construction.Passes.Delay.DepositRepairLabels.freshRendered_ne_old_face (fields a n) j
      _ ho e _ he rfl

/-- Each old generator follows the installed typed DELAY summand and its
actual normalized renderer, then the F-family catalog entry. -/
theorem oldTile_mem_U0 (a : Params) (j : Fin 4) (i : Fin (oldPoints a).length) :
    oldTile a j i ∈ Tile.Construction.Labels.Inventory.r5Inventory.stock := by
  have hlive : (key a).live = true := by
    obtain ⟨ph,bit,first,final,hk⟩ := key_deposit a
    simp [hk,DKey.live]
  let raw := Tile.Construction.Passes.Delay.StructuralRoutePrefix.prefixTile a.1 a.2.1 (key a) 31 0
      i
  have hraw : raw ∈ Tile.Construction.Passes.Delay.Inventory.delayFamily.stock := by
    apply (Tile.Construction.Passes.Delay.Inventory.mem_delayFamily_stock_iff raw).mpr
    apply Or.inr
    exact Tile.Construction.Family.Family.gen_mem_stock
        Tile.Construction.Passes.Delay.StructuralRouteRoles.routeFamily
      ⟨(a.1,a.2.1,⟨a.2.2.val,hlive⟩),.prefix i⟩
  have htag : GlueLift.liftTile Tile.Construction.Family.F0DelayTagged.taggedSpell raw ∈
      Tile.Construction.Family.F0.taggedFamily.stock := by
    rw [Tile.Construction.Family.F0.tagged_stock]
    apply Finset.mem_union_left
    apply (Tile.Construction.Family.F0Four.mem_stock_iff _).mpr
    apply Or.inr ∘ Or.inl
    exact (Tile.Construction.Family.F0DelayTagged.mem_dlyTagged_iff _).mpr ⟨raw,hraw,rfl⟩
  rw [Tile.Construction.Labels.Inventory.r5Inventory,Tile.Construction.Family.Inventory.mem_stock]
  refine ⟨Tile.Construction.Labels.Inventory.Fam.f j,?_⟩
  change oldTile a j i ∈ (Tile.Construction.Family.F0.family j).stock
  rw [Tile.Construction.Family.F0.family_eq_base,
      Tile.Construction.Family.F0.mem_stock_baseFamily_iff]
  exact ⟨_,htag,rfl⟩

theorem E_subset_U0 : E ⊆ Tile.Construction.Labels.Inventory.r5Inventory.stock := by
  intro t ht
  obtain ⟨a,j,i,rfl⟩ := (mem_E_iff t).mp ht
  exact oldTile_mem_U0 a j i

theorem E_disjoint_N : Disjoint E N := by
  apply Finset.disjoint_left.mpr
  intro t he hn
  apply Finset.disjoint_left.mp N_disjoint_oldStock hn
  rw [Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock]
  exact Finset.mem_union_left _ (E_subset_U0 he)

/-- No duplicate occurrence in any old family can survive physical
subtraction, and the fresh family cannot add a deleted physical function. -/
theorem deleted_not_mem_star (t : PhysicalTile 3 String) (he : t ∈ E) :
    t ∉ starInventory.stock := by
  intro ht
  rcases (mem_star_iff t).mp ht with ⟨_,hne⟩ | hn
  · exact hne he
  · exact Finset.disjoint_left.mp E_disjoint_N he hn

end Tile.Construction.Passes.Delay.DepositRepairStock



end

-- source: Tile.Construction.Passes.Delay.DepositBoundaryEncoding
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.DepositBoundaryEncoding

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.Core

open Tile.Construction.Passes.Delay.SpellingFields

open Tile.Construction.Passes.Delay.WestSpelling

theorem noAt_nat (n : Nat) : NoAt (toString n) :=
  nat_separator_absent n '@' (by decide)

theorem noAt_append_iff (s t : String) : NoAt (s ++ t) ↔ NoAt s ∧ NoAt t := by
  simp only [NoAt,String.toList_append,List.mem_append,not_or]

theorem noAt_mode (μ : Mode) : NoAt (modeSpell μ) := by
  cases μ <;> unfold NoAt modeSpell <;> decide

theorem noAt_parity (p : Parity) : NoAt (paritySpell p) := by
  cases p <;> unfold NoAt paritySpell <;> decide

theorem noAt_bit (b : Bool) : NoAt (bitSpell b) := by
  cases b <;> unfold NoAt bitSpell <;> decide

theorem noAt_key (k : DKey) : NoAt (keySpell k) := by
  cases k with
  | idle ph =>
    simp only [keySpell,noAt_append_iff,noAt_nat,and_true]
    unfold NoAt; decide
  | dormant => unfold NoAt keySpell; decide
  | deposit ph bit first final =>
    simp only [keySpell,noAt_append_iff,noAt_nat,noAt_bit,and_true]
    cases first <;> cases final <;> unfold NoAt <;> decide

theorem noAt_resetToken (token : ResetToken) :
    NoAt (Tile.Construction.Passes.Delay.NorthSpelling.resetTokenSpell token) := by
  cases token with
  | live k => exact noAt_key k
  | dormant s =>
    cases hv : Tile.Construction.Passes.Delay.StateView.view s with
    | idle ph =>
      simp only [Tile.Construction.Passes.Delay.NorthSpelling.resetTokenSpell,hv,Bool.false_eq_true,
          ↓reduceIte]
      unfold NoAt; decide
    | output ph first held seen =>
      cases seen <;> cases held <;>
        simp only [Tile.Construction.Passes.Delay.NorthSpelling.resetTokenSpell,hv,
            Bool.false_eq_true,↓reduceIte]
      all_goals first
      | (unfold NoAt; decide)
      | (simp only [noAt_append_iff,noAt_nat,and_true]
         cases first <;> unfold NoAt <;> decide)

theorem noAt_reset (μ : Mode) (p : Parity) (token : ResetToken) :
    NoAt (Tile.Construction.Passes.Delay.NorthSpelling.resetStartSpell μ p token) := by
  unfold Tile.Construction.Passes.Delay.NorthSpelling.resetStartSpell
  simp only [noAt_append_iff,noAt_mode,noAt_parity,noAt_resetToken,and_true]
  unfold NoAt; decide

theorem noAt_tail (μ : Mode) (p : Parity) (k : DKey) :
    NoAt (Tile.Construction.Passes.Delay.Spelling.routeSpell μ p k .tailFork) := by
  unfold Tile.Construction.Passes.Delay.Spelling.routeSpell
      Tile.Construction.Passes.Delay.Spelling.routePortSpell
  simp only [noAt_append_iff,noAt_mode,noAt_parity,noAt_key,and_true]
  unfold NoAt; decide

theorem modeSpell_injective : Function.Injective modeSpell := by
  intro a b h; cases a <;> cases b <;> simp_all [modeSpell]

theorem paritySpell_injective : Function.Injective paritySpell := by
  intro a b h; cases a <;> cases b <;> simp_all [paritySpell]

theorem bitSpell_injective : Function.Injective bitSpell := by
  intro a b h; cases a <;> cases b <;> simp_all [bitSpell]

theorem flags_injective (f z f' z' : Bool)
    (h : (if f then "F" else "") ++ (if z then "Z" else "") =
      (if f' then "F" else "") ++ (if z' then "Z" else "")) : f = f' ∧ z = z' := by
  cases f <;> cases z <;> cases f' <;> cases z' <;> simp_all

theorem keySpell_deposit_reflect (m n : Nat) (b c f g z w : Bool)
    (h : keySpell (.deposit m b f z) = keySpell (.deposit n c g w)) :
    m = n ∧ b = c ∧ f = g ∧ z = w := by
  have hblit : "b" = String.singleton 'b' := by decide
  have h0 : toString m ++ String.singleton 'b' ++
        (bitSpell b ++ ((if f then "F" else "") ++ (if z then "Z" else ""))) =
      toString n ++ String.singleton 'b' ++
        (bitSpell c ++ ((if g then "F" else "") ++ (if w then "Z" else ""))) := by
    apply (String.append_right_inj "DLYd").mp
    simpa only [keySpell,hblit,String.append_assoc] using h
  obtain ⟨hm,ht⟩ := nat_field_inj 'b' (by decide) _ _ _ _ h0
  obtain ⟨hb,hfz⟩ := string_fixed_prefix_inj (bitSpell b) _ (bitSpell c) _
    (by cases b <;> cases c <;> decide) ht
  obtain ⟨hf,hz⟩ := flags_injective f z g w hfz
  exact ⟨hm,bitSpell_injective hb,hf,hz⟩

theorem keySpell_deposit_ne_dormant (ph : Nat) (bit first final : Bool) :
    keySpell (.deposit ph bit first final) ≠ keySpell .dormant := by
  intro h
  have hlit : "DLYdormant" = "DLYd" ++ (String.singleton 'o' ++ "rmant") := by decide
  have h0 : toString ph ++ ("b" ++ bitSpell bit ++
      (if first then "F" else "") ++ (if final then "Z" else "")) =
      String.singleton 'o' ++ "rmant" := by
    apply (String.append_right_inj "DLYd").mp
    simpa only [keySpell,hlit,String.append_assoc] using h
  exact nat_start_ne ph _ "rmant" 'o' (by decide) h0

theorem keySpell_idle_ne_deposit (m n : Nat) (bit first final : Bool) :
    keySpell (.idle m) ≠ keySpell (.deposit n bit first final) := by
  intro h
  have hh := congrArg (fun s : String => s.toList.take 4) h
  simp [keySpell,String.toList_append] at hh

theorem keySpell_idle_ne_dormant (m : Nat) :
    keySpell (.idle m) ≠ keySpell .dormant := by
  intro h
  have hh := congrArg (fun s : String => s.toList.take 4) h
  simp [keySpell,String.toList_append] at hh

theorem keySpell_injective : Function.Injective keySpell := by
  intro a b h
  cases a with
  | idle m =>
    cases b with
    | idle n =>
      apply congrArg DKey.idle
      apply Nat.repr_injective
      exact (String.append_right_inj "DLYi").mp h
    | deposit n bit first final => exact False.elim (keySpell_idle_ne_deposit m n bit first final h)
    | dormant => exact False.elim (keySpell_idle_ne_dormant m h)
  | deposit m bit first final =>
    cases b with
    | idle n => exact False.elim (keySpell_idle_ne_deposit n m bit first final h.symm)
    | deposit n bit' first' final' =>
      obtain ⟨rfl,rfl,rfl,rfl⟩ := keySpell_deposit_reflect m n bit bit' first first' final final' h
      rfl
    | dormant => exact False.elim (keySpell_deposit_ne_dormant m bit first final h)
  | dormant =>
    cases b with
    | idle n => exact False.elim (keySpell_idle_ne_dormant n h.symm)
    | deposit n bit first final => exact False.elim (keySpell_deposit_ne_dormant n bit first
        final h.symm)
    | dormant => rfl

/-- Every dormant-token branch has a distinct source constructor head.
Only live targets are reflected; no injectivity of arbitrary dormant
tokens is asserted. -/
theorem dormantStem_ne_live (tail : String) (k : DKey) (hk : k.live = true) :
    "DLYdormant" ++ tail ≠ keySpell k := by
  cases k with
  | dormant => simp [DKey.live] at hk
  | idle ph =>
    intro h
    have hh := congrArg (fun s : String => s.toList.take 4) h
    simp [keySpell,String.toList_append] at hh
  | deposit ph bit first final =>
    intro h
    have hlit : "DLYdormant" = "DLYd" ++ (String.singleton 'o' ++ "rmant") := by decide
    have h0 : toString ph ++ ("b" ++ bitSpell bit ++
        (if first then "F" else "") ++ (if final then "Z" else "")) =
        String.singleton 'o' ++ ("rmant" ++ tail) := by
      apply (String.append_right_inj "DLYd").mp
      simpa only [keySpell,hlit,String.append_assoc] using h.symm
    exact nat_start_ne ph _ _ 'o' (by decide) h0

theorem invalidStem_ne_key (k : DKey) : "INVALID-DORMANT-STATE" ≠ keySpell k := by
  intro h
  have hh := congrArg (fun s : String => s.toList.take 1) h
  cases k <;> simp [keySpell,String.toList_append] at hh

theorem dormantToken_ne_live (s : DState) (k : DKey) (hk : k.live = true) :
    Tile.Construction.Passes.Delay.NorthSpelling.resetTokenSpell (.dormant s) ≠ keySpell k := by
  cases hv : Tile.Construction.Passes.Delay.StateView.view s with
  | idle ph =>
    simpa only [Tile.Construction.Passes.Delay.NorthSpelling.resetTokenSpell,hv,Bool.false_eq_true,
        ↓reduceIte] using invalidStem_ne_key k
  | output ph first held seen =>
    cases seen <;> cases held <;>
      simp only [Tile.Construction.Passes.Delay.NorthSpelling.resetTokenSpell,hv,Bool.false_eq_true,
          ↓reduceIte]
    all_goals first
    | exact invalidStem_ne_key k
    | (simpa only [String.append_assoc] using
        dormantStem_ne_live (toString ph.val ++ (if first then "F" else "")) k hk)
    | (have hlit : "DLYdormantFZ" = "DLYdormant" ++ "FZ" := by decide
       rw [hlit]
       exact dormantStem_ne_live "FZ" k hk)

theorem resetToken_eq_live (t : ResetToken) (k : DKey) (hk : k.live = true)
    (h : Tile.Construction.Passes.Delay.NorthSpelling.resetTokenSpell t = keySpell k) :
        t = .live k := by
  cases t with
  | live k' => exact congrArg ResetToken.live (keySpell_injective h)
  | dormant s => exact False.elim (dormantToken_ne_live s k hk h)

theorem resetSpell_live_reflect (μ ν : Mode) (p q : Parity) (t : ResetToken) (k : DKey)
    (hk : k.live = true)
    (h : Tile.Construction.Passes.Delay.NorthSpelling.resetStartSpell μ p t =
      Tile.Construction.Passes.Delay.NorthSpelling.resetStartSpell ν q (.live k)) :
    μ = ν ∧ p = q ∧ t = .live k := by
  obtain ⟨hbody,hmode⟩ := string_fixed_suffix_inj
    ("c43-r1-reset-start[" ++ paritySpell p ++ "," ++
      Tile.Construction.Passes.Delay.NorthSpelling.resetTokenSpell t ++ "]~") (modeSpell μ)
    ("c43-r1-reset-start[" ++ paritySpell q ++ "," ++ keySpell k ++ "]~") (modeSpell ν)
    (by cases μ <;> cases ν <;> decide) h
  have htail : paritySpell p ++ ("," ++ Tile.Construction.Passes.Delay.NorthSpelling.resetTokenSpell
      t) =
      paritySpell q ++ ("," ++ keySpell k) := by
    apply (String.append_right_inj "c43-r1-reset-start[").mp
    simpa only [String.append_assoc] using (String.append_left_inj "]~").mp hbody
  obtain ⟨hpar,htok⟩ := string_fixed_prefix_inj (paritySpell p) _ (paritySpell q) _
    (by cases p <;> cases q <;> decide) htail
  exact ⟨modeSpell_injective hmode,paritySpell_injective hpar,
    resetToken_eq_live t k hk ((String.append_right_inj ",").mp htok)⟩

theorem tailSpell_reflect (μ ν : Mode) (p q : Parity) (k l : DKey)
    (h : Tile.Construction.Passes.Delay.Spelling.routeSpell μ p k .tailFork =
      Tile.Construction.Passes.Delay.Spelling.routeSpell ν q l .tailFork) : μ = ν ∧ p = q ∧ k =
          l := by
  obtain ⟨hbody,hmode⟩ := string_fixed_suffix_inj
    ("c43-r1-reset-tail-fork[" ++ paritySpell p ++ "]" ++ "#" ++ keySpell k ++ "~") (modeSpell μ)
    ("c43-r1-reset-tail-fork[" ++ paritySpell q ++ "]" ++ "#" ++ keySpell l ++ "~") (modeSpell ν)
    (by cases μ <;> cases ν <;> decide) h
  have htail : paritySpell p ++ ("]" ++ ("#" ++ keySpell k)) =
      paritySpell q ++ ("]" ++ ("#" ++ keySpell l)) := by
    apply (String.append_right_inj "c43-r1-reset-tail-fork[").mp
    simpa only [String.append_assoc] using (String.append_left_inj "~").mp hbody
  obtain ⟨hpar,hkey⟩ := string_fixed_prefix_inj (paritySpell p) _ (paritySpell q) _
    (by cases p <;> cases q <;> decide) htail
  exact ⟨modeSpell_injective hmode,paritySpell_injective hpar,
    keySpell_injective ((String.append_right_inj "#").mp ((String.append_right_inj "]").mp hkey))⟩

theorem boundary_reset (μ : Mode) (p : Parity) (t : ResetToken) (j : Fin 4) :
    Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered (.resetStart μ p t) j =
      Tile.Construction.Family.F0DelayTagged.render
          (Tile.Construction.Passes.Delay.NorthSpelling.resetStartSpell μ p t,j) := by
  simp [Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered,
      Tile.Construction.Family.F0DelayTagged.taggedSpell,
    Tile.Construction.Family.FrameAction.standard_rotLabel,
        Tile.Construction.Family.FrameAction.tagAdd,Tile.Construction.Passes.Delay.Spelling.spell]

theorem boundary_tail (μ : Mode) (p : Parity) (k : DKey) (j : Fin 4) :
    Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered (.route μ p k .tailFork) j =
      Tile.Construction.Family.F0DelayTagged.render
          (Tile.Construction.Passes.Delay.Spelling.routeSpell μ p k .tailFork,j) := by
  simp [Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered,
      Tile.Construction.Family.F0DelayTagged.taggedSpell,
    Tile.Construction.Family.FrameAction.standard_rotLabel,
        Tile.Construction.Family.FrameAction.tagAdd,Tile.Construction.Passes.Delay.Spelling.spell]

end Tile.Construction.Passes.Delay.DepositBoundaryEncoding



end

-- source: Tile.Construction.Passes.Delay.DepositProbeTailBoundary
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.DepositProbeTailBoundary

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.Control

attribute [local irreducible] Tile.Construction.Labels.Inventory.r5Inventory
    Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam

theorem query_mode (q : Query) : ∃ stem μ,
    querySpell q = stem ++ "~" ++ Tile.Construction.Passes.Delay.WestSpelling.modeSpell μ := by
  cases q with
  | reset μ p t =>
    refine ⟨"c43-r1-reset-start[" ++ Tile.Construction.Passes.Delay.WestSpelling.paritySpell p ++
        "," ++
      Tile.Construction.Passes.Delay.NorthSpelling.resetTokenSpell t ++ "]",μ,?_⟩
    unfold querySpell Tile.Construction.Passes.Delay.NorthSpelling.resetStartSpell
    rw [show "]~" = "]" ++ "~" from by decide]
    simp only [String.append_assoc]
  | tail μ p k => exact ⟨_,μ,rfl⟩
  | excursion μ p ph b f z n => exact ⟨_,μ,rfl⟩

theorem mode_ne_closed (stem : String) (μ : Mode) (s : String)
    (hs : Tile.Construction.Labels.SourceLabelGrammar.Closed s) (j k : Fin 4) :
    Tile.Construction.Family.F0DelayTagged.render (stem ++ "~" ++
        Tile.Construction.Passes.Delay.WestSpelling.modeSpell μ,j) ≠
      Tile.Construction.Labels.SourceSpell.frame s k := by
  rw [render_eq_frame]
  cases μ with
  | D =>
    have h := Tile.Construction.Labels.SourceLabelGrammar.framed_mode_ne_closed stem false hs j k
    simp only [Bool.false_eq_true,↓reduceIte] at h
    rw [show "~D" = "~" ++ "D" from by decide] at h
    simpa only [Tile.Construction.Passes.Delay.WestSpelling.modeSpell,String.append_assoc] using h
  | T =>
    have h := Tile.Construction.Labels.SourceLabelGrammar.framed_mode_ne_closed stem true hs j k
    simp only [Bool.false_eq_true,↓reduceIte] at h
    rw [show "~T" = "~" ++ "T" from by decide] at h
    simpa only [Tile.Construction.Passes.Delay.WestSpelling.modeSpell,String.append_assoc] using h

theorem mode_ne_side (stem : String) (μ : Mode) (s : String) (j k side : Fin 4) :
    Tile.Construction.Family.F0DelayTagged.render (stem ++ "~" ++
        Tile.Construction.Passes.Delay.WestSpelling.modeSpell μ,j) ≠
      Tile.Construction.Labels.SourceSpell.frame (Tile.Construction.Labels.SourceSpell.side s side)
          k := by
  rw [render_eq_frame]
  cases μ with
  | D =>
    have h := Tile.Construction.Labels.SourceLabelGrammar.framed_mode_ne_side stem s false j k side
    simp only [Bool.false_eq_true,↓reduceIte] at h
    rw [show "~D" = "~" ++ "D" from by decide] at h
    simpa only [Tile.Construction.Passes.Delay.WestSpelling.modeSpell,String.append_assoc] using h
  | T =>
    have h := Tile.Construction.Labels.SourceLabelGrammar.framed_mode_ne_side stem s true j k side
    simp only [Bool.false_eq_true,↓reduceIte] at h
    rw [show "~T" = "~" ++ "T" from by decide] at h
    simpa only [Tile.Construction.Passes.Delay.WestSpelling.modeSpell,String.append_assoc] using h

theorem append_closed (s : String) : Tile.Construction.Labels.SourceLabelGrammar.Closed
    (s ++ "]") := by
  unfold Tile.Construction.Labels.SourceLabelGrammar.Closed
      Tile.Construction.Labels.SourceLabelGrammar.lastChar
  rw [String.toList_append,List.getLast?_append]
  rfl

theorem rlab_closed (name : String) (args : List String) :
    Tile.Construction.Labels.SourceLabelGrammar.Closed
        (Tile.Construction.Labels.SourceSpell.rlab name args) := by
  unfold Tile.Construction.Labels.SourceSpell.rlab Tile.Construction.Labels.SourceSpell.lab
  exact append_closed _

theorem guide_closed (p : Bool) :
    Tile.Construction.Labels.SourceLabelGrammar.Closed
        (Tile.Construction.Race.Race55Source.baseSpell (.guideFork p)) := by
  unfold Tile.Construction.Race.Race55Source.baseSpell
  exact rlab_closed _ _

theorem launch_closed (p : Bool) :
    Tile.Construction.Labels.SourceLabelGrammar.Closed
        (Tile.Construction.Race.Race55Source.baseSpell (.launchNorth p)) := by
  unfold Tile.Construction.Race.Race55Source.baseSpell
  exact rlab_closed _ _

theorem query_ne_oldFork (q : Query) (j k : Fin 4) (p : Bool) (e : Direction 3) :
    Tile.Construction.Prefix.ProbeTailForkReplacementDesign.oldFork k p e ≠
        some (framedQuery q j) := by
  intro h
  obtain ⟨stem,μ,hm⟩ := query_mode q
  rcases oldFork_faces k p e _ h with hg | hr | hn
  · exact mode_ne_closed stem μ _ (guide_closed p) j k
      (by simpa only [framedQuery,hm] using hg)
  · exact mode_ne_side stem μ _ j k 0 (by simpa only [framedQuery,hm] using hr)
  · exact mode_ne_closed stem μ _ (launch_closed p) j k
      (by simpa only [framedQuery,hm] using hn)

theorem seamLabel_eq (s : Fin 4) (p : Bool) :
    Tile.Construction.Prefix.ProbeTailForkReplacementDesign.seamLabel s p =
      Tile.Construction.Labels.SourceSpell.frame (Tile.Construction.Labels.SourceSpell.side
          (Tile.Construction.Race.Race55Source.baseSpell (.resetTerminal p)) s) 2 := rfl

theorem query_ne_seamFork (q : Query) (j k : Fin 4) (p : Bool) (e : Direction 3) :
    Tile.Construction.FrameZero.ApexSeamRepair.seamFork k p e ≠ some (framedQuery q j) := by
  unfold Tile.Construction.FrameZero.ApexSeamRepair.seamFork
      Tile.Construction.Prefix.ProbeTailForkReplacementDesign.newFork
  split_ifs with he
  · intro h
    obtain ⟨stem,μ,hm⟩ := query_mode q
    exact mode_ne_side stem μ _ j 2 (k+2)
      (by simpa only [framedQuery,hm,seamLabel_eq] using (Option.some.inj h).symm)
  · exact query_ne_oldFork q j k p e

theorem U5_fibre_query (q : Query) (j : Fin 4) (e : Direction 3) :
    Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam.fibre e (some (framedQuery q j)) =
      Tile.Construction.Labels.Inventory.r5Inventory.fibre e (some (framedQuery q j)) :=
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam_fibre_eq e _
    (fun k p _ => query_ne_oldFork q j k p e)
    (fun k p _ => query_ne_seamFork q j k p e)

end Tile.Construction.Passes.Delay.DepositProbeTailBoundary



end

-- source: Tile.Construction.Passes.Delay.DepositCatalogForeign
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.DepositCatalogForeign

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.DepositProbeTailBoundary

attribute [local irreducible] Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam

attribute [local irreducible] Tile.Construction.Family.FamiliesSmall.legKeys

theorem gate_namespace (μ : Mode) (p : Parity) :
    (Tile.Construction.Family.F0DelayTagged.gateBase μ p).toList[7]? = some 'n' := by
  dsimp only [Tile.Construction.Family.F0DelayTagged.gateBase]
  repeat (apply char_append)
  decide

theorem query_char_zero (q : Query) : (querySpell q).toList[0]? = some 'c' := by
  cases q <;>
    dsimp only [querySpell,Tile.Construction.Passes.Delay.NorthSpelling.resetStartSpell,
      Tile.Construction.Passes.Delay.Spelling.routeSpell,
          Tile.Construction.Passes.Delay.Spelling.routePortSpell]
  all_goals repeat (apply char_append)
  all_goals decide

end Tile.Construction.Passes.Delay.DepositCatalogForeign



end

-- source: Tile.Construction.Passes.Delay.DepositPrefixForeign
section

set_option autoImplicit false

set_option linter.unusedSimpArgs false

namespace Tile.Construction.Passes.Delay.DepositPrefixForeign

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Checker.TreeStock (xm xp ym yp zm zp)

open Tile.Construction.Passes.Delay.Control

theorem PrefixHead.append {l : String} (h : PrefixHead l) (x : String) :
    PrefixHead (l ++ x) := by
  obtain ⟨pc,hp,hl⟩ := h
  refine ⟨pc,hp,hl.trans ?_⟩
  rw [String.toList_append]
  exact List.prefix_append _ _

theorem Head.of_prefix {l : String} (h : PrefixHead l) : Head l := Or.inl h

theorem head_of (p : String) (pc : List Char) (hp : p = String.ofList pc)
    (hs : SepC pc) : PrefixHead p := by
  subst hp
  exact ⟨pc, hs, by simpa only [String.toList_ofList] using (List.prefix_refl pc)⟩

section Drop

open Tile.Construction.Prefix.DropSource

end Drop

theorem QueryStem.append {l : String} (h : QueryStem l) (x : String) :
    QueryStem (l ++ x) := by
  obtain ⟨q,hq,hl⟩ := h
  refine ⟨q,hq,hl.trans ?_⟩
  rw [String.toList_append]
  exact List.prefix_append _ _

theorem query_of (p : String) (pc : List Char) (hp : p = String.ofList pc)
    (hs : QueryC pc) : QueryStem p := by
  subst hp
  simpa only [QueryStem,String.toList_ofList] using hs

/-- Every live-key reset spelling has its DELAY key prefix. -/
theorem live_reset_query (μ : Mode) (p : Parity) (k : DKey) :
    QueryStem (Tile.Construction.Passes.Delay.NorthSpelling.resetStartSpell μ p (.live k)) := by
  cases p <;> cases k <;>
    dsimp only [Tile.Construction.Passes.Delay.NorthSpelling.resetStartSpell,
      Tile.Construction.Passes.Delay.NorthSpelling.resetTokenSpell,
      Tile.Construction.Passes.Delay.WestSpelling.paritySpell,
          Tile.Construction.Passes.Delay.WestSpelling.keySpell] <;>
    ((
        (try simp only [Bool.false_eq_true, ↓reduceIte,
           ← String.append_assoc, String.reduceAppend]
         repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                             exact Tile.Construction.Passes.Delay.DepositPrefixForeign.query_of _ _ String.ofList_toList.symm
                                 (by decide +kernel))) | apply QueryStem.append))))

/-- The explicit fallback marker has a short fixed query prefix. The
literal check concerns that prefix only, before its remaining suffix. -/
theorem invalid_reset_query (μ : Mode) (p : Parity) :
    QueryStem ("c43-r1-reset-start[" ++ Tile.Construction.Passes.Delay.WestSpelling.paritySpell p ++
      "," ++ "INVALID-DORMANT-STATE" ++ "]~" ++
      Tile.Construction.Passes.Delay.WestSpelling.modeSpell μ) := by
  cases p with
  | even =>
    have h : QueryStem "c43-r1-reset-start[e,I" :=
      query_of _ (['c', '4', '3', '-', 'r', '1', '-', 'r', 'e', 's', 'e', 't', '-', 's', 't', 'a', 'r', 't', '[', 'e', ',', 'I']) rfl (by decide)
    simpa only [Tile.Construction.Passes.Delay.WestSpelling.paritySpell, ← String.append_assoc,
      String.reduceAppend] using
      (h.append "NVALID-DORMANT-STATE]~").append
          (Tile.Construction.Passes.Delay.WestSpelling.modeSpell μ)
  | odd =>
    have h : QueryStem "c43-r1-reset-start[o,I" :=
      query_of _ (['c', '4', '3', '-', 'r', '1', '-', 'r', 'e', 's', 'e', 't', '-', 's', 't', 'a', 'r', 't', '[', 'o', ',', 'I']) rfl (by decide)
    simpa only [Tile.Construction.Passes.Delay.WestSpelling.paritySpell, ← String.append_assoc,
      String.reduceAppend] using
      (h.append "NVALID-DORMANT-STATE]~").append
          (Tile.Construction.Passes.Delay.WestSpelling.modeSpell μ)

/-- Raw dormant tokens either carry the dormant spelling or the explicit
invalid marker, both separated from Q6SER/PROBE reset keys. -/
theorem dormant_reset_query (μ : Mode) (p : Parity) (s : DState) :
    QueryStem (Tile.Construction.Passes.Delay.NorthSpelling.resetStartSpell μ p (.dormant s)) := by
  have htoken : Tile.Construction.Passes.Delay.NorthSpelling.resetTokenSpell (.dormant s) =
      (match Tile.Construction.Passes.Delay.StateView.view s with
       | .output phase first held false =>
           if held then "DLYdormantFZ"
           else "DLYdormant" ++ toString phase.val ++ (if first then "F" else "")
       | _ => "INVALID-DORMANT-STATE") := rfl
  cases hv : Tile.Construction.Passes.Delay.StateView.view s with
  | idle ph =>
    simp only [hv] at htoken
    unfold Tile.Construction.Passes.Delay.NorthSpelling.resetStartSpell
    rw [htoken]
    exact invalid_reset_query μ p
  | output ph first held seen =>
    simp only [hv] at htoken
    unfold Tile.Construction.Passes.Delay.NorthSpelling.resetStartSpell
    rw [htoken]
    cases seen with
    | false =>
      cases p <;> cases held <;>
        dsimp only [Tile.Construction.Passes.Delay.WestSpelling.paritySpell] <;> ((
                                                                                     (try simp only [Bool.false_eq_true, ↓reduceIte,
                                                                                        ← String.append_assoc, String.reduceAppend]
                                                                                      repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                                                          exact Tile.Construction.Passes.Delay.DepositPrefixForeign.query_of _ _ String.ofList_toList.symm
                                                                                                              (by decide +kernel))) | apply QueryStem.append))))
    | true => exact invalid_reset_query μ p

/-- Arbitrary key fields do not alter the reset-tail prefix. -/
theorem tail_query (μ : Mode) (p : Parity) (k : DKey) :
    QueryStem (Tile.Construction.Passes.Delay.Spelling.routeSpell μ p k .tailFork) := by
  cases p <;> cases k <;> dsimp only [Tile.Construction.Passes.Delay.Spelling.routeSpell,
    Tile.Construction.Passes.Delay.Spelling.routePortSpell,
        Tile.Construction.Passes.Delay.WestSpelling.paritySpell,
    Tile.Construction.Passes.Delay.WestSpelling.keySpell] <;> ((
                                                                  (try simp only [Bool.false_eq_true, ↓reduceIte,
                                                                     ← String.append_assoc, String.reduceAppend]
                                                                   repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                                       exact Tile.Construction.Passes.Delay.DepositPrefixForeign.query_of _ _ String.ofList_toList.symm
                                                                                           (by decide +kernel))) | apply QueryStem.append))))

/-- Arbitrary phase and edge indices do not alter the excursion prefix. -/
theorem excursion_query (μ : Mode) (p : Parity) (ph : Nat)
    (bit first final : Bool) (n : Nat) :
    QueryStem (Tile.Construction.Passes.Delay.Spelling.routeSpell μ p (.deposit ph bit first final)
      (.excursionEdge n)) := by
  dsimp only [Tile.Construction.Passes.Delay.Spelling.routeSpell,
      Tile.Construction.Passes.Delay.Spelling.routePortSpell]
  ((
      (try simp only [Bool.false_eq_true, ↓reduceIte,
         ← String.append_assoc, String.reduceAppend]
       repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                           exact Tile.Construction.Passes.Delay.DepositPrefixForeign.query_of _ _ String.ofList_toList.symm
                               (by decide +kernel))) | apply QueryStem.append))))

/-- An unframed unkeyed PROBE tail is shorter than every compatible
DELAY tail prefix, and distinct from every other query class. -/
theorem probeTail_not_query (p : Bool) : ¬ QueryStem (probeTail p) := by
  cases p <;> unfold QueryStem probeTail Tile.Construction.Prefix.ProbeResetLN.spell
  all_goals dsimp only [Tile.Construction.Prefix.ProbeReader.paritySpell]
  all_goals decide

/-- Prefix incomparability, with the explicit unkeyed-tail case, excludes
physical label equality directly. -/
theorem Head.ne_query {a b : String} (ha : Head a) (hb : QueryStem b) : a ≠ b := by
  rcases ha with ⟨pc,hp,hpa⟩ | ⟨p,rfl⟩
  · obtain ⟨q,hq,hqb⟩ := hb
    intro he
    rw [he] at hpa
    rcases List.prefix_or_prefix_of_prefix hpa hqb with h | h
    · exact (hp q hq).1 h
    · exact (hp q hq).2 h
  · intro he
    exact probeTail_not_query p (he.symm ▸ hb)

end Tile.Construction.Passes.Delay.DepositPrefixForeign



end

-- source: Tile.Construction.Passes.Delay.DepositCatalogSources
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.DepositCatalogSources

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.DepositProbeTailBoundary

open Tile.Construction.Passes.Delay.DepositCatalogForeign

open Tile.Construction.Passes.Delay.DepositPrefixForeign

attribute [local irreducible] Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam

/-- The shared grammar includes every reset token, not only its reachable
live cases; INVALID spellings remain explicit in the upstream parser. -/
theorem query_stem (q : Query) : QueryStem (querySpell q) := by
  cases q with
  | reset μ p t =>
    cases t with
    | live k => exact live_reset_query μ p k
    | dormant s => exact dormant_reset_query μ p s
  | tail μ p k => exact tail_query μ p k
  | excursion μ p ph b f z n => exact excursion_query μ p ph b f z n

theorem sourcePrefix_append (pre s tail : String) (h : SourcePrefix pre s) :
    SourcePrefix pre (s ++ tail) := by
  unfold SourcePrefix at h ⊢
  rw [String.toList_append]
  exact h.trans (List.prefix_append _ _)

theorem sourcePrefix_factor (pre s : String) (h : SourcePrefix pre s) :
    ∃ tail : String, s = pre ++ tail := by
  obtain ⟨tail,ht⟩ := h
  refine ⟨String.ofList tail,?_⟩
  apply String.toList_injective
  simpa only [String.toList_append,String.toList_ofList] using ht.symm

end Tile.Construction.Passes.Delay.DepositCatalogSources



end

-- source: Tile.Construction.Native.RotatedRef
section

set_option autoImplicit false

set_option linter.unusedSectionVars false

namespace Tile.Construction.Native.RotatedRef

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

noncomputable section

section Generic

variable {La Lb : Type} [DecidableEq La] [DecidableEq Lb]

/-- Positive bond under all-positive strengths: equal, non-blank faces. -/
theorem pos_bond_iff {L : Type} [DecidableEq L] (G : GluePhysics L)
    (hG : ∀ l, 0 < G.strength l) (a b : GluePort L) :
    0 < G.bond a b ↔ a = b ∧ b.isSome := by
  rw [GluePhysics.bond_pos_iff]
  constructor
  · rintro ⟨l, rfl, rfl, -⟩
    simp
  · rintro ⟨rfl, h⟩
    obtain ⟨l, rfl⟩ := Option.isSome_iff_exists.mp h
    exact ⟨l, rfl, rfl, hG l⟩

end Generic

section Native

open Tile.Construction.Native.KeyParams (frameTile)

open Tile.Construction.Native.QT (rhoPow)

end Native

end

end Tile.Construction.Native.RotatedRef



end

-- source: Tile.Construction.Passes.Delay.DepositSignature
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.DepositSignature

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.DepositBoundaryEncoding

theorem noAt_firstWord (b : Bool) : NoAt (if b then "first" else "middle") := by
  cases b <;> unfold NoAt <;> decide

theorem noAt_routePort (p : Parity) (port : Tile.Construction.Passes.Delay.Core.RoutePort) :
    NoAt (Tile.Construction.Passes.Delay.Spelling.routePortSpell p port) := by
  cases port <;> dsimp only [Tile.Construction.Passes.Delay.Spelling.routePortSpell]
  all_goals simp only [noAt_append_iff,noAt_parity,noAt_nat,noAt_firstWord,and_true]
  all_goals unfold NoAt
  all_goals decide

theorem noAt_route (μ : Mode) (p : Parity) (key : DKey)
    (port : Tile.Construction.Passes.Delay.Core.RoutePort) :
    NoAt (Tile.Construction.Passes.Delay.Spelling.routeSpell μ p key port) := by
  unfold Tile.Construction.Passes.Delay.Spelling.routeSpell
  simp only [noAt_append_iff,noAt_routePort,noAt_key,noAt_mode,true_and]
  unfold NoAt; decide

theorem noAt_querySpell (q : Tile.Construction.Passes.Delay.DepositProbeTailBoundary.Query) :
    NoAt (Tile.Construction.Passes.Delay.DepositProbeTailBoundary.querySpell q) := by
  cases q with
  | reset μ p token => exact noAt_reset μ p token
  | tail μ p key => exact noAt_tail μ p key
  | excursion μ p ph b f z n => exact noAt_route μ p (.deposit ph b f z) (.excursionEdge n)

theorem dly_render_query_reflect (g : Tile.Construction.Passes.Delay.Core.Label) (j r : Fin 4)
    (q : Tile.Construction.Passes.Delay.DepositProbeTailBoundary.Query)
    (h : Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered g j =
        Tile.Construction.Passes.Delay.DepositProbeTailBoundary.framedQuery q r) :
    (Tile.Construction.Family.F0DelayTagged.taggedSpell g).1 =
        Tile.Construction.Passes.Delay.DepositProbeTailBoundary.querySpell q ∧
      ((Tile.Construction.Family.FrameAction.standard String).rotLabel j
          (Tile.Construction.Family.F0DelayTagged.taggedSpell g)).2 = r := by
  apply Tile.Construction.Passes.Delay.DepositRepairLabels.render_no_at_injective _ _ _ _
    (noAt_taggedSpell g) (noAt_querySpell q)
  exact h

/-- Decimal edge indices and complete control keys are decoded symbolically;
the old excursion signature has no bounded-index or scheduled-row premise. -/
theorem excursionSpell_reflect (μ ν : Mode) (p q : Parity) (k l : DKey) (m n : Nat)
    (h : Tile.Construction.Passes.Delay.Spelling.routeSpell μ p k (.excursionEdge m) =
      Tile.Construction.Passes.Delay.Spelling.routeSpell ν q l (.excursionEdge n)) :
    μ = ν ∧ p = q ∧ m = n ∧ k = l := by
  obtain ⟨hbody,hmode⟩ := Tile.Construction.Passes.Delay.SpellingFields.string_fixed_suffix_inj
    ("c43-r1-edge[dlyx," ++ Tile.Construction.Passes.Delay.WestSpelling.paritySpell p ++ "," ++
      toString m ++ "]" ++ "#" ++ Tile.Construction.Passes.Delay.WestSpelling.keySpell k ++ "~")
    (Tile.Construction.Passes.Delay.WestSpelling.modeSpell μ)
    ("c43-r1-edge[dlyx," ++ Tile.Construction.Passes.Delay.WestSpelling.paritySpell q ++ "," ++
      toString n ++ "]" ++ "#" ++ Tile.Construction.Passes.Delay.WestSpelling.keySpell l ++ "~")
    (Tile.Construction.Passes.Delay.WestSpelling.modeSpell ν)
    (by cases μ <;> cases ν <;> decide) h
  have htail : Tile.Construction.Passes.Delay.WestSpelling.paritySpell p ++
        ("," ++ toString m ++ "]" ++ "#" ++ Tile.Construction.Passes.Delay.WestSpelling.keySpell
            k) =
      Tile.Construction.Passes.Delay.WestSpelling.paritySpell q ++
        ("," ++ toString n ++ "]" ++ "#" ++ Tile.Construction.Passes.Delay.WestSpelling.keySpell
            l) := by
    apply (String.append_right_inj "c43-r1-edge[dlyx,").mp
    simpa only [String.append_assoc] using (String.append_left_inj "~").mp hbody
  obtain ⟨hpar,hrest⟩ := Tile.Construction.Passes.Delay.SpellingFields.string_fixed_prefix_inj
    (Tile.Construction.Passes.Delay.WestSpelling.paritySpell p) _
    (Tile.Construction.Passes.Delay.WestSpelling.paritySpell q) _
    (by cases p <;> cases q <;> decide) htail
  have hnum : toString m ++ String.singleton ']' ++ ("#" ++
      Tile.Construction.Passes.Delay.WestSpelling.keySpell k) =
      toString n ++ String.singleton ']' ++
          ("#" ++ Tile.Construction.Passes.Delay.WestSpelling.keySpell l) := by
    have hlit : "]" = String.singleton ']' := rfl
    have hrest' : "," ++
        (toString m ++ "]" ++ "#" ++ Tile.Construction.Passes.Delay.WestSpelling.keySpell k) =
        "," ++ (toString n ++ "]" ++ "#" ++ Tile.Construction.Passes.Delay.WestSpelling.keySpell
            l) := by
      simpa only [String.append_assoc] using hrest
    have he := (String.append_right_inj ",").mp hrest'
    simpa only [hlit,String.append_assoc] using he
  obtain ⟨hm,hkey⟩ := Tile.Construction.Passes.Delay.SpellingFields.nat_field_inj ']' (by decide) m
      n _ _ hnum
  exact ⟨modeSpell_injective hmode,paritySpell_injective hpar,hm,
    keySpell_injective ((String.append_right_inj "#").mp hkey)⟩

theorem old_excursion_start (ph : Nat) (bit first final : Bool) :
    ∃ rest, Tile.Construction.Passes.Delay.StructuralRouteGeometry.excursionPoints 31 0 ph bit first final =
      (31,2,0) :: (32,2,0) :: rest := by
  have hc : ∃ rest, Tile.Construction.Passes.Delay.StructuralRouteGeometry.excursionCorners 31 0
      (Tile.Construction.Passes.Delay.StructuralRouteGeometry.depositOffset ph) bit first final =
      (31,2,0) :: (34,2,0) :: rest := by
    cases first <;> cases final <;> exact ⟨_,rfl⟩
  obtain ⟨rest,hc⟩ := hc
  rw [Tile.Construction.Passes.Delay.StructuralRouteGeometry.excursionPoints,
    Tile.Construction.Passes.Delay.PrefixGeometry.polyline_cleanCorners,hc]
  simp only [Tile.Construction.Passes.Fan.StructuralGuide.polyline]
  norm_num [Tile.Construction.Passes.Fan.StructuralGuide.axisSegment,List.range_succ]

theorem oldPoints_start (a : Tile.Construction.Passes.Delay.DepositRepairStock.Params) :
    ∃ rest, Tile.Construction.Passes.Delay.DepositRepairStock.oldPoints a = (31,2,0) :: (32,2,0) ::
        rest := by
  obtain ⟨ph,b,f,z,hk⟩ := Tile.Construction.Passes.Delay.DepositRepairStock.key_deposit a
  obtain ⟨rest,hr⟩ := old_excursion_start ph b f z
  unfold Tile.Construction.Passes.Delay.DepositRepairStock.oldPoints
  simp only [hk,Tile.Construction.Passes.Delay.StructuralRouteGeometry.prefixPoints]
  cases z <;> simp only [Bool.false_eq_true,↓reduceIte,hr,List.cons_append]
  all_goals exact ⟨_,rfl⟩

/-- Every old deposit-prefix physical type has a signature face. At zero
the distinct east output supplies it; elsewhere the incoming rule does. -/
theorem oldTyped_dlyx_face (a : Tile.Construction.Passes.Delay.DepositRepairStock.Params)
    (i : Fin (Tile.Construction.Passes.Delay.DepositRepairStock.oldPoints a).length) :
    ∃ (e : Direction 3) (n : Nat),
      Tile.Construction.Passes.Delay.StructuralRoutePrefix.prefixTile a.1 a.2.1
          (Tile.Construction.Passes.Delay.DepositRepairStock.key a) 31 0 i e =
        some (.route a.1 a.2.1 (Tile.Construction.Passes.Delay.DepositRepairStock.key a)
            (.excursionEdge n)) := by
  obtain ⟨ph,b,f,z,hk⟩ := Tile.Construction.Passes.Delay.DepositRepairStock.key_deposit a
  by_cases hz : i.val = 0
  · obtain ⟨rest,hs⟩ := oldPoints_start a
    have hn : i.val + 1 < (Tile.Construction.Passes.Delay.DepositRepairStock.oldPoints
        a).length := by
      simp only [hs,List.length_cons]
      omega
    have hh : Tile.Construction.Passes.Delay.StructuralRoutePrefix.point
        (Tile.Construction.Passes.Delay.DepositRepairStock.oldPoints a) i = (31,2,0) := by
      simp [Tile.Construction.Passes.Delay.StructuralRoutePrefix.point,hs,hz]
    have hnext : Tile.Construction.Passes.Delay.StructuralRoutePrefix.point
        (Tile.Construction.Passes.Delay.DepositRepairStock.oldPoints a)
        ⟨i.val+1,hn⟩ = (32,2,0) := by
      simp [Tile.Construction.Passes.Delay.StructuralRoutePrefix.point,hs,hz]
    have hin : Tile.Construction.Passes.Fan.StructuralGuide.toward
        (Tile.Construction.Passes.Delay.StructuralRoutePrefix.point
            (Tile.Construction.Passes.Delay.DepositRepairStock.oldPoints a) i)
        (Tile.Construction.Passes.Delay.StructuralRoutePrefix.prior
            (Tile.Construction.Passes.Delay.DepositRepairStock.oldPoints a) (31,1,0) i) = ym := by
      simp [hh,Tile.Construction.Passes.Delay.StructuralRoutePrefix.prior,hz,
          Tile.Construction.Passes.Fan.StructuralGuide.toward,ym]
    have hout : Tile.Construction.Passes.Fan.StructuralGuide.toward
        (Tile.Construction.Passes.Delay.StructuralRoutePrefix.point
            (Tile.Construction.Passes.Delay.DepositRepairStock.oldPoints a) i)
        (Tile.Construction.Passes.Delay.StructuralRoutePrefix.point
            (Tile.Construction.Passes.Delay.DepositRepairStock.oldPoints a) ⟨i.val+1,hn⟩) = xp := by
      rw [hh,hnext]
      rfl
    simp only [hz,Nat.zero_add] at hn hout
    refine ⟨xp,0,?_⟩
    change Tile.Construction.Passes.Delay.StructuralRoutePrefix.serialTile
        (Tile.Construction.Passes.Delay.DepositRepairStock.oldPoints a) (31,1,0)
      (.resetStart a.1 a.2.1 (.live (Tile.Construction.Passes.Delay.DepositRepairStock.key a)))
      (Tile.Construction.Passes.Delay.StructuralRoutePrefix.prefixEdge a.1 a.2.1
          (Tile.Construction.Passes.Delay.DepositRepairStock.key a))
      (Tile.Construction.Passes.Delay.StructuralRoutePrefix.prefixFinal a.1 a.2.1
          (Tile.Construction.Passes.Delay.DepositRepairStock.key a)) i xp = _
    simp only [Tile.Construction.Passes.Delay.StructuralRoutePrefix.serialTile,hin,
      if_neg (by decide : xp ≠ ym),hz,Nat.zero_add,dif_pos hn,hout,if_pos rfl,
      Tile.Construction.Passes.Delay.StructuralRoutePrefix.prefixEdge,hk,hz,ite_true]
  · refine ⟨Tile.Construction.Passes.Fan.StructuralGuide.toward
      (Tile.Construction.Passes.Delay.StructuralRoutePrefix.point
          (Tile.Construction.Passes.Delay.DepositRepairStock.oldPoints a) i)
      (Tile.Construction.Passes.Delay.StructuralRoutePrefix.prior
          (Tile.Construction.Passes.Delay.DepositRepairStock.oldPoints a) (31,1,0) i),i.val-1,?_⟩
    change Tile.Construction.Passes.Delay.StructuralRoutePrefix.serialTile
        (Tile.Construction.Passes.Delay.DepositRepairStock.oldPoints a) (31,1,0)
      (.resetStart a.1 a.2.1 (.live (Tile.Construction.Passes.Delay.DepositRepairStock.key a)))
      (Tile.Construction.Passes.Delay.StructuralRoutePrefix.prefixEdge a.1 a.2.1
          (Tile.Construction.Passes.Delay.DepositRepairStock.key a))
      (Tile.Construction.Passes.Delay.StructuralRoutePrefix.prefixFinal a.1 a.2.1
          (Tile.Construction.Passes.Delay.DepositRepairStock.key a)) i _ = _
    simp only [Tile.Construction.Passes.Delay.StructuralRoutePrefix.serialTile,if_pos rfl,if_neg hz]
    simp only [Tile.Construction.Passes.Delay.StructuralRoutePrefix.prefixEdge,hk]

theorem oldTile_dlyx_face (a : Tile.Construction.Passes.Delay.DepositRepairStock.Params) (j : Fin 4)
    (i : Fin (Tile.Construction.Passes.Delay.DepositRepairStock.oldPoints a).length) :
    ∃ (e : Direction 3) (ph : Nat) (b f z : Bool) (n : Nat),
      Tile.Construction.Passes.Delay.DepositRepairStock.key a = .deposit ph b f z ∧
      Tile.Construction.Passes.Delay.DepositRepairStock.oldTile a j i e =
        some (Tile.Construction.Passes.Delay.DepositProbeTailBoundary.framedQuery
            (.excursion a.1 a.2.1 ph b f z n) j) := by
  obtain ⟨ph,b,f,z,hk⟩ := Tile.Construction.Passes.Delay.DepositRepairStock.key_deposit a
  obtain ⟨e,n,he⟩ := oldTyped_dlyx_face a i
  refine ⟨(Tile.Construction.Family.FrameAction.standard String).rotDir j e,ph,b,f,z,n,hk,?_⟩
  simp only [Tile.Construction.Passes.Delay.DepositRepairStock.oldTile,
      Tile.Construction.Passes.Delay.DepositRepairStock.renderTile,
    GlueLift.liftTile_apply,Tile.Construction.Family.FrameAction.rotateTile_apply,
        Equiv.symm_apply_apply,
    he,Option.map_some]
  simp only [Tile.Construction.Family.F0DelayTagged.taggedSpell,
      Tile.Construction.Passes.Delay.Spelling.spell,
    Tile.Construction.Family.FrameAction.standard_rotLabel,
        Tile.Construction.Family.FrameAction.tagAdd,Equiv.coe_fn_mk,zero_add,
    Tile.Construction.Passes.Delay.DepositProbeTailBoundary.framedQuery,
        Tile.Construction.Passes.Delay.DepositProbeTailBoundary.querySpell,hk]

theorem E_has_dlyx (t : PhysicalTile 3 String) (ht : t ∈
    Tile.Construction.Passes.Delay.DepositRepairStock.E) :
    ∃ (e : Direction 3) (μ : Mode) (p : Parity) (ph : Nat) (b f z : Bool)
      (n : Nat) (j : Fin 4),
      t e = some (Tile.Construction.Passes.Delay.DepositProbeTailBoundary.framedQuery
          (.excursion μ p ph b f z n) j) := by
  obtain ⟨a,j,i,rfl⟩ := (Tile.Construction.Passes.Delay.DepositRepairStock.mem_E_iff t).mp ht
  obtain ⟨e,ph,b,f,z,n,_,he⟩ := oldTile_dlyx_face a j i
  exact ⟨e,a.1,a.2.1,ph,b,f,z,n,j,he⟩

end Tile.Construction.Passes.Delay.DepositSignature



end

-- source: Tile.Construction.Passes.Delay.DepositFBoundary
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.DepositFBoundary

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.DepositProbeTailBoundary

open Tile.Construction.Passes.Delay.DepositCatalogForeign

open Tile.Construction.Passes.Delay.DepositCatalogSources

open Tile.Construction.Passes.Delay.DepositPrefixForeign

theorem typed_prefix_no_dormant (μ ν : Mode) (p q : Parity) (k : DKey) (s : DState)
    (i : Fin (Tile.Construction.Passes.Delay.StructuralRouteGeometry.prefixPoints 31 0 k).length)
        (e : Direction 3) :
    Tile.Construction.Passes.Delay.StructuralRoutePrefix.prefixTile μ p k 31 0 i e ≠
      some (.resetStart ν q (.dormant s)) := by
  apply Tile.Construction.Passes.Delay.StructuralSerialReceivers.serialTile_ne_label
    (Tile.Construction.Passes.Delay.StructuralRouteGeometry.prefixPoints 31 0 k) (31,1,0)
    (.resetStart μ p (.live k)) (Tile.Construction.Passes.Delay.StructuralRoutePrefix.prefixEdge μ p
        k)
    (Tile.Construction.Passes.Delay.StructuralRoutePrefix.prefixFinal μ p k) i
        (.resetStart ν q (.dormant s))
  · simp
  · intro n
    cases k <;> simp [Tile.Construction.Passes.Delay.StructuralRoutePrefix.prefixEdge]
  · intro d l hf he
    cases k with
    | idle ph => cases hf; cases he
    | dormant => cases hf
    | deposit ph bit first final =>
      cases final <;> simp only [Tile.Construction.Passes.Delay.StructuralRoutePrefix.prefixFinal]
                          at hf <;>
        cases hf <;> cases he

/-- No dormant token is a live prefix input; the source station's dormant
reset emission is on yp, outside this receiving face. -/
theorem typed_dormant_reset_empty (μ : Mode) (p : Parity) (s : DState) :
    Tile.Construction.Passes.Delay.Inventory.delayFamily.fibre ym
        (some (.resetStart μ p (.dormant s))) = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro t ht
  obtain ⟨hs,hf⟩ := Tile.Construction.Family.Family.mem_fibre.mp ht
  rcases Tile.Construction.Passes.Delay.ExitReceivers.exit_wire_source t hs ym (Or.inr rfl)
    (.resetStart μ p (.dormant s)) rfl hf with
    ⟨ν,q,u,b,r,rfl⟩ | ⟨ν,q,u,i,rfl⟩
  · cases r <;> simp only [Tile.Construction.Passes.Delay.Reader.readerTile] at hf <;>
      split_ifs at hf <;> simp_all
  · exact typed_prefix_no_dormant ν μ q p (keyOf u.val) s i ym hf

theorem dly_state_prefix (s : DState) : SourcePrefix "DLY."
    (Tile.Construction.Passes.Delay.Control.stateName s) := by
  unfold Tile.Construction.Passes.Delay.Control.stateName
  cases hv : s.val <;> ((repeat (first | apply sourcePrefix_append | decide)))

theorem dly_lo_head (μ : Mode) (p : Parity) (s : DState) (n : Nat) :
    Head (Tile.Construction.Passes.Delay.NorthSpelling.spell μ (.lo p s n)) := by
  obtain ⟨tail,ht⟩ := sourcePrefix_factor _ _ (dly_state_prefix s)
  have he : (Parity.even == Parity.even) = true := rfl
  have ho : (Parity.odd == Parity.even) = false := rfl
  cases p <;> dsimp only [Tile.Construction.Passes.Delay.NorthSpelling.spell,
    Tile.Construction.Passes.Delay.NorthSpelling.portSpell,
        Tile.Construction.Passes.Delay.NorthSpelling.northBase]
  all_goals simp only [Tile.Construction.Passes.Delay.Control.sourceStateName,he,ho,↓reduceIte,ht,
    Tile.Construction.Passes.Delay.WestSpelling.paritySpell]
  all_goals ((
                (apply Head.of_prefix; (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                (try simp only [Bool.false_eq_true, ↓reduceIte,
                                   ← String.append_assoc, String.reduceAppend]
                                 repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                     exact Tile.Construction.Passes.Delay.DepositPrefixForeign.head_of _ _ String.ofList_toList.symm
                                                         (by decide +kernel))) | apply PrefixHead.append)))))))

theorem dly_north_head (μ : Mode) (port : Tile.Construction.Passes.Delay.Core.NorthPort) :
    Head (Tile.Construction.Passes.Delay.NorthSpelling.spell μ port) := by
  cases port with
  | lo p s n => exact dly_lo_head μ p s n
  | _ => dsimp only [Tile.Construction.Passes.Delay.NorthSpelling.spell,
      Tile.Construction.Passes.Delay.NorthSpelling.portSpell,
      Tile.Construction.Passes.Delay.NorthSpelling.northBase]
         ((
             (apply Head.of_prefix; (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                             (try simp only [Bool.false_eq_true, ↓reduceIte,
                                ← String.append_assoc, String.reduceAppend]
                              repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                  exact Tile.Construction.Passes.Delay.DepositPrefixForeign.head_of _ _ String.ofList_toList.symm
                                                      (by decide +kernel))) | apply PrefixHead.append)))))))

theorem other_dly_head (g : Tile.Construction.Passes.Delay.Core.Label) (hg : OtherDly g) :
    Head (Tile.Construction.Family.F0DelayTagged.taggedSpell g).1 := by
  cases g with
  | north μ port => exact dly_north_head μ port
  | guide μ p s port =>
    cases port <;> dsimp only [Tile.Construction.Family.F0DelayTagged.taggedSpell,
        Tile.Construction.Passes.Delay.Spelling.spell,
      Tile.Construction.Passes.Delay.NorthSpelling.guidePortSpell] <;> ((
                                                                           (apply Head.of_prefix; (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                                           (try simp only [Bool.false_eq_true, ↓reduceIte,
                                                                                              ← String.append_assoc, String.reduceAppend]
                                                                                            repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                                                                exact Tile.Construction.Passes.Delay.DepositPrefixForeign.head_of _ _ String.ofList_toList.symm
                                                                                                                    (by decide +kernel))) | apply PrefixHead.append)))))))
  | excursion μ p s b =>
    change Head "UNUSED-EXCURSION-LABEL"
    ((
        (apply Head.of_prefix; (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                        (try simp only [Bool.false_eq_true, ↓reduceIte,
                           ← String.append_assoc, String.reduceAppend]
                         repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                             exact Tile.Construction.Passes.Delay.DepositPrefixForeign.head_of _ _ String.ofList_toList.symm
                                                 (by decide +kernel))) | apply PrefixHead.append)))))))
  | west g =>
    rcases g with ⟨μ,p,k,port⟩
    cases port <;> dsimp only [Tile.Construction.Family.F0DelayTagged.taggedSpell,
        Tile.Construction.Passes.Delay.Spelling.spell,
      Tile.Construction.Passes.Delay.WestSpelling.spell,
          Tile.Construction.Passes.Delay.WestSpelling.portSpell] <;> ((
                                                                         (apply Head.of_prefix; (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                                         (try simp only [Bool.false_eq_true, ↓reduceIte,
                                                                                            ← String.append_assoc, String.reduceAppend]
                                                                                          repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                                                              exact Tile.Construction.Passes.Delay.DepositPrefixForeign.head_of _ _ String.ofList_toList.symm
                                                                                                                  (by decide +kernel))) | apply PrefixHead.append)))))))
  | route μ p k port =>
    cases port <;> try exact False.elim hg
    all_goals dsimp only [Tile.Construction.Family.F0DelayTagged.taggedSpell,
        Tile.Construction.Passes.Delay.Spelling.spell,
      Tile.Construction.Passes.Delay.Spelling.routeSpell,
          Tile.Construction.Passes.Delay.Spelling.routePortSpell]
    all_goals ((
                  (apply Head.of_prefix; (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                  (try simp only [Bool.false_eq_true, ↓reduceIte,
                                     ← String.append_assoc, String.reduceAppend]
                                   repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                       exact Tile.Construction.Passes.Delay.DepositPrefixForeign.head_of _ _ String.ofList_toList.symm
                                                           (by decide +kernel))) | apply PrefixHead.append)))))))
  | resetStart μ p t => exact False.elim hg
  | gate μ p => exact False.elim hg

theorem dly_boundary_cases (g : Tile.Construction.Passes.Delay.Core.Label) (hg : ¬ OtherDly g) :
    (∃ μ p t, g = .resetStart μ p t) ∨
    (∃ μ p k, g = .route μ p k .tailFork) ∨
    (∃ μ p k n, g = .route μ p k (.excursionEdge n)) ∨
    (∃ μ p, g = .gate μ p) := by
  cases g with
  | resetStart μ p t => exact Or.inl ⟨μ,p,t,rfl⟩
  | gate μ p => exact Or.inr (Or.inr (Or.inr ⟨μ,p,rfl⟩))
  | route μ p k port =>
    cases port with
    | tailFork => exact Or.inr (Or.inl ⟨μ,p,k,rfl⟩)
    | excursionEdge n => exact Or.inr (Or.inr (Or.inl ⟨μ,p,k,n,rfl⟩))
    | _ => exact False.elim (hg trivial)
  | _ => exact False.elim (hg trivial)

theorem reset_chars (μ : Mode) (p : Parity) (t : Tile.Construction.Passes.Delay.Core.ResetToken) :
    (Tile.Construction.Passes.Delay.NorthSpelling.resetStartSpell μ p t).toList[7]? = some 'r' ∧
    (Tile.Construction.Passes.Delay.NorthSpelling.resetStartSpell μ p t).toList[13]? =
        some 's' := by
  constructor <;> dsimp only [Tile.Construction.Passes.Delay.NorthSpelling.resetStartSpell]
  all_goals repeat (apply char_append)
  all_goals decide

theorem tail_chars (μ : Mode) (p : Parity) (k : DKey) :
    (Tile.Construction.Passes.Delay.Spelling.routeSpell μ p k .tailFork).toList[7]? = some 'r' ∧
    (Tile.Construction.Passes.Delay.Spelling.routeSpell μ p k .tailFork).toList[13]? =
        some 't' := by
  constructor <;> dsimp only [Tile.Construction.Passes.Delay.Spelling.routeSpell,
      Tile.Construction.Passes.Delay.Spelling.routePortSpell]
  all_goals repeat (apply char_append)
  all_goals decide

theorem excursion_char (μ : Mode) (p : Parity) (k : DKey) (n : Nat) :
    (Tile.Construction.Passes.Delay.Spelling.routeSpell μ p k (.excursionEdge n)).toList[7]? =
        some 'e' := by
  dsimp only [Tile.Construction.Passes.Delay.Spelling.routeSpell,
      Tile.Construction.Passes.Delay.Spelling.routePortSpell]
  repeat (apply char_append)
  decide

theorem dly_reset_live_preimage (g : Tile.Construction.Passes.Delay.Core.Label) (j r : Fin 4)
    (μ : Mode) (p : Parity) (k : DKey) (hk : k.live = true)
    (h : Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered g j =
      framedQuery (.reset μ p (.live k)) r) :
    g = .resetStart μ p (.live k) ∧ j = r := by
  obtain ⟨hb,hj⟩ := Tile.Construction.Passes.Delay.DepositSignature.dly_render_query_reflect g j r
      (.reset μ p (.live k)) h
  by_cases hg : OtherDly g
  · exact False.elim ((other_dly_head g hg).ne_query (query_stem (.reset μ p (.live k))) hb)
  · rcases dly_boundary_cases g hg with ⟨ν,q,t,rfl⟩ | ⟨ν,q,l,rfl⟩ | ⟨ν,q,l,n,rfl⟩ | ⟨ν,q,rfl⟩
    · obtain ⟨hν,hq,ht⟩ :=
        Tile.Construction.Passes.Delay.DepositBoundaryEncoding.resetSpell_live_reflect ν μ q p t k
        hk hb
      subst ν; subst q; subst t
      exact ⟨rfl,by simpa [Tile.Construction.Family.F0DelayTagged.taggedSpell,
          Tile.Construction.Family.FrameAction.standard_rotLabel,
        Tile.Construction.Family.FrameAction.tagAdd] using hj⟩
    · have hc := congrArg (fun s : String => s.toList[13]?) hb
      dsimp only [Tile.Construction.Family.F0DelayTagged.taggedSpell,
          Tile.Construction.Passes.Delay.Spelling.spell,querySpell] at hc
      rw [(tail_chars ν q l).2,(reset_chars μ p (.live k)).2] at hc
      contradiction
    · have hc := congrArg (fun s : String => s.toList[7]?) hb
      dsimp only [Tile.Construction.Family.F0DelayTagged.taggedSpell,
          Tile.Construction.Passes.Delay.Spelling.spell,querySpell] at hc
      rw [excursion_char ν q l n,(reset_chars μ p (.live k)).1] at hc
      contradiction
    · have hc := congrArg (fun s : String => s.toList[7]?) hb
      dsimp only [Tile.Construction.Family.F0DelayTagged.taggedSpell,
          Tile.Construction.Passes.Delay.Spelling.spell,querySpell] at hc
      rw [gate_namespace ν q,(reset_chars μ p (.live k)).1] at hc
      contradiction

theorem dly_tail_preimage (g : Tile.Construction.Passes.Delay.Core.Label) (j r : Fin 4)
    (μ : Mode) (p : Parity) (k : DKey)
    (h : Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered g j =
        framedQuery (.tail μ p k) r) :
    g = .route μ p k .tailFork ∧ j = r := by
  obtain ⟨hb,hj⟩ := Tile.Construction.Passes.Delay.DepositSignature.dly_render_query_reflect g j r
      (.tail μ p k) h
  by_cases hg : OtherDly g
  · exact False.elim ((other_dly_head g hg).ne_query (query_stem (.tail μ p k)) hb)
  · rcases dly_boundary_cases g hg with ⟨ν,q,t,rfl⟩ | ⟨ν,q,l,rfl⟩ | ⟨ν,q,l,n,rfl⟩ | ⟨ν,q,rfl⟩
    · have hc := congrArg (fun s : String => s.toList[13]?) hb
      dsimp only [Tile.Construction.Family.F0DelayTagged.taggedSpell,
          Tile.Construction.Passes.Delay.Spelling.spell,querySpell] at hc
      rw [(reset_chars ν q t).2,(tail_chars μ p k).2] at hc
      contradiction
    · obtain ⟨hν,hq,hk⟩ := Tile.Construction.Passes.Delay.DepositBoundaryEncoding.tailSpell_reflect
        ν μ q p l k hb
      subst ν; subst q; subst l
      exact ⟨rfl,by simpa [Tile.Construction.Family.F0DelayTagged.taggedSpell,
          Tile.Construction.Family.FrameAction.standard_rotLabel,
        Tile.Construction.Family.FrameAction.tagAdd] using hj⟩
    · have hc := congrArg (fun s : String => s.toList[7]?) hb
      dsimp only [Tile.Construction.Family.F0DelayTagged.taggedSpell,
          Tile.Construction.Passes.Delay.Spelling.spell,querySpell] at hc
      rw [excursion_char ν q l n,(tail_chars μ p k).1] at hc
      contradiction
    · have hc := congrArg (fun s : String => s.toList[7]?) hb
      dsimp only [Tile.Construction.Family.F0DelayTagged.taggedSpell,
          Tile.Construction.Passes.Delay.Spelling.spell,querySpell] at hc
      rw [gate_namespace ν q,(tail_chars μ p k).1] at hc
      contradiction

theorem dly_excursion_preimage (g : Tile.Construction.Passes.Delay.Core.Label) (j r : Fin 4)
    (μ : Mode) (p : Parity) (ph : Nat) (b f z : Bool) (n : Nat)
    (h : Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered g j =
      framedQuery (.excursion μ p ph b f z n) r) :
    g = .route μ p (.deposit ph b f z) (.excursionEdge n) ∧ j = r := by
  obtain ⟨hb,hj⟩ := Tile.Construction.Passes.Delay.DepositSignature.dly_render_query_reflect g j r
    (.excursion μ p ph b f z n) h
  by_cases hg : OtherDly g
  · exact False.elim ((other_dly_head g hg).ne_query
      (query_stem (.excursion μ p ph b f z n)) hb)
  · rcases dly_boundary_cases g hg with ⟨ν,q,t,rfl⟩ | ⟨ν,q,l,rfl⟩ | ⟨ν,q,l,m,rfl⟩ | ⟨ν,q,rfl⟩
    · have hc := congrArg (fun s : String => s.toList[7]?) hb
      dsimp only [Tile.Construction.Family.F0DelayTagged.taggedSpell,
          Tile.Construction.Passes.Delay.Spelling.spell,querySpell] at hc
      rw [(reset_chars ν q t).1,excursion_char μ p (.deposit ph b f z) n] at hc
      contradiction
    · have hc := congrArg (fun s : String => s.toList[7]?) hb
      dsimp only [Tile.Construction.Family.F0DelayTagged.taggedSpell,
          Tile.Construction.Passes.Delay.Spelling.spell,querySpell] at hc
      rw [(tail_chars ν q l).1,excursion_char μ p (.deposit ph b f z) n] at hc
      contradiction
    · obtain ⟨hν,hq,hm,hl⟩ := Tile.Construction.Passes.Delay.DepositSignature.excursionSpell_reflect
        ν μ q p l (.deposit ph b f z) m n hb
      subst ν; subst q; subst m; subst l
      exact ⟨rfl,by simpa [Tile.Construction.Family.F0DelayTagged.taggedSpell,
          Tile.Construction.Family.FrameAction.standard_rotLabel,
        Tile.Construction.Family.FrameAction.tagAdd] using hj⟩
    · have hc := congrArg (fun s : String => s.toList[7]?) hb
      dsimp only [Tile.Construction.Family.F0DelayTagged.taggedSpell,
          Tile.Construction.Passes.Delay.Spelling.spell,querySpell] at hc
      rw [gate_namespace ν q,excursion_char μ p (.deposit ph b f z) n] at hc
      contradiction

theorem dly_reset_shape (g : Tile.Construction.Passes.Delay.Core.Label) (j r : Fin 4)
    (μ : Mode) (p : Parity) (token : Tile.Construction.Passes.Delay.Core.ResetToken)
    (h : Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered g j =
        framedQuery (.reset μ p token) r) :
    ∃ ν q t, g = .resetStart ν q t ∧ j = r := by
  obtain ⟨hb,hj⟩ := Tile.Construction.Passes.Delay.DepositSignature.dly_render_query_reflect g j r
      (.reset μ p token) h
  by_cases hg : OtherDly g
  · exact False.elim ((other_dly_head g hg).ne_query (query_stem (.reset μ p token)) hb)
  · rcases dly_boundary_cases g hg with ⟨ν,q,t,rfl⟩ | ⟨ν,q,l,rfl⟩ | ⟨ν,q,l,n,rfl⟩ | ⟨ν,q,rfl⟩
    · exact ⟨ν,q,t,rfl,by simpa [Tile.Construction.Family.F0DelayTagged.taggedSpell,
        Tile.Construction.Family.FrameAction.standard_rotLabel,
        Tile.Construction.Family.FrameAction.tagAdd] using hj⟩
    · have hc := congrArg (fun s : String => s.toList[13]?) hb
      dsimp only [Tile.Construction.Family.F0DelayTagged.taggedSpell,
          Tile.Construction.Passes.Delay.Spelling.spell,querySpell] at hc
      rw [(tail_chars ν q l).2,(reset_chars μ p token).2] at hc
      contradiction
    · have hc := congrArg (fun s : String => s.toList[7]?) hb
      dsimp only [Tile.Construction.Family.F0DelayTagged.taggedSpell,
          Tile.Construction.Passes.Delay.Spelling.spell,querySpell] at hc
      rw [excursion_char ν q l n,(reset_chars μ p token).1] at hc
      contradiction
    · have hc := congrArg (fun s : String => s.toList[7]?) hb
      dsimp only [Tile.Construction.Family.F0DelayTagged.taggedSpell,
          Tile.Construction.Passes.Delay.Spelling.spell,querySpell] at hc
      rw [gate_namespace ν q,(reset_chars μ p token).1] at hc
      contradiction

theorem prefix_reset_key_eq (μ ν : Mode) (p q : Parity) (k target : DKey)
    (i : Fin (Tile.Construction.Passes.Delay.StructuralRouteGeometry.prefixPoints 31 0 k).length)
        (e : Direction 3)
    (h : Tile.Construction.Passes.Delay.StructuralRoutePrefix.prefixTile μ p k 31 0 i e =
      some (.resetStart ν q (.live target))) : k = target := by
  obtain hin | hout | hfinal :=
                          Tile.Construction.Passes.Delay.SerialClassifier.serialTile_face_cases
    (Tile.Construction.Passes.Delay.StructuralRouteGeometry.prefixPoints 31 0 k) (31,1,0)
        (.resetStart μ p (.live k))
    (Tile.Construction.Passes.Delay.StructuralRoutePrefix.prefixEdge μ p k)
        (Tile.Construction.Passes.Delay.StructuralRoutePrefix.prefixFinal μ p k)
    i e (.resetStart ν q (.live target)) h
  · obtain ⟨_,hg⟩ := hin
    by_cases hz : i.val = 0
    · simp only [hz,↓reduceIte] at hg
      exact Tile.Construction.Passes.Delay.Core.ResetToken.live.inj
          (Tile.Construction.Passes.Delay.Core.Label.resetStart.inj hg).2.2
    · simp only [hz,↓reduceIte] at hg
      cases k <;> simp [Tile.Construction.Passes.Delay.StructuralRoutePrefix.prefixEdge] at hg
  · obtain ⟨_,_,hg⟩ := hout
    cases k <;> simp [Tile.Construction.Passes.Delay.StructuralRoutePrefix.prefixEdge] at hg
  · cases k with
    | idle ph => simp [Tile.Construction.Passes.Delay.StructuralRoutePrefix.prefixFinal] at hfinal
    | dormant => simp [Tile.Construction.Passes.Delay.StructuralRoutePrefix.prefixFinal] at hfinal
    | deposit ph bit first final =>
      cases final <;> simp [Tile.Construction.Passes.Delay.StructuralRoutePrefix.prefixFinal]
                          at hfinal

theorem typed_reset_receiver_live (t : PhysicalTile 3 Tile.Construction.Passes.Delay.Core.Label)
    (ht : t ∈ Tile.Construction.Passes.Delay.Inventory.delayFamily.stock)
    (μ : Mode) (p : Parity) (token : Tile.Construction.Passes.Delay.Core.ResetToken)
    (h : t ym = some (.resetStart μ p token)) :
    ∃ k, token = .live k ∧ k.live = true := by
  cases token with
  | dormant s =>
    have hm := Tile.Construction.Family.Family.mem_fibre.mpr ⟨ht,h⟩
    rw [typed_dormant_reset_empty μ p s] at hm
    exact False.elim (Finset.notMem_empty t hm)
  | live k =>
    refine ⟨k,rfl,?_⟩
    rcases Tile.Construction.Passes.Delay.ExitReceivers.exit_wire_source t ht ym (Or.inr rfl)
      (.resetStart μ p (.live k)) rfl h with
      ⟨ν,q,u,b,r,rfl⟩ | ⟨ν,q,u,i,rfl⟩
    · cases r <;> simp only [Tile.Construction.Passes.Delay.Reader.readerTile] at h <;>
        split_ifs at h <;> simp_all
    · have hk := prefix_reset_key_eq ν μ q p (keyOf u.val) k i ym h
      exact hk ▸ u.property

theorem dlyComponent_mem (j : Fin 4) (t : PhysicalTile 3 String) :
    t ∈ (dlyComponent j).stock ↔ ∃ u ∈ Tile.Construction.Passes.Delay.Inventory.delayFamily.stock,
      dlyRenderedTile j u = t := by
  constructor
  · intro h
    obtain ⟨i,rfl⟩ := Tile.Construction.Family.Family.mem_stock.mp h
    exact ⟨_,Tile.Construction.Family.Family.gen_mem_stock
        Tile.Construction.Passes.Delay.Inventory.delayFamily i,rfl⟩
  · rintro ⟨u,hu,rfl⟩
    obtain ⟨i,rfl⟩ := Tile.Construction.Family.Family.mem_stock.mp hu
    exact Tile.Construction.Family.Family.gen_mem_stock (dlyComponent j) i

theorem dlyRenderedTile_face (j : Fin 4) (t : PhysicalTile 3
    Tile.Construction.Passes.Delay.Core.Label)
    (e : Direction 3) :
    dlyRenderedTile j t e =
      (t (((Tile.Construction.Family.FrameAction.standard String).rotDir j).symm e)).map
        (fun g => Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered g j) := by
  simp only [dlyRenderedTile,Tile.Construction.Passes.Delay.DepositRepairStock.renderTile,
      GlueLift.liftTile_apply,
    Tile.Construction.Family.FrameAction.rotateTile_apply,Option.map_map]
  rfl

/-- A symbolic label preimage transports the complete physical fibre,
including the component frame and the query frame independently. -/
theorem dly_fibre_mem_iff (q : Query) (g : Tile.Construction.Passes.Delay.Core.Label)
    (hpre : ∀ (a : Tile.Construction.Passes.Delay.Core.Label) (j r : Fin 4),
      Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered a j = framedQuery q r →
          a = g ∧ j = r)
    (hlabel : ∀ r, Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered g r =
        framedQuery q r)
    (j r : Fin 4) (e : Direction 3) (t : PhysicalTile 3 String) :
    t ∈ (dlyComponent j).fibre ((Tile.Construction.Family.FrameAction.standard String).rotDir r e)
      (some (framedQuery q r)) ↔
    j = r ∧ ∃ u ∈ Tile.Construction.Passes.Delay.Inventory.delayFamily.fibre e (some g),
      dlyRenderedTile j u = t := by
  constructor
  · intro ht
    obtain ⟨hs,hf⟩ := Tile.Construction.Family.Family.mem_fibre.mp ht
    obtain ⟨u,hu,rfl⟩ := (dlyComponent_mem j t).mp hs
    rw [dlyRenderedTile_face] at hf
    obtain ⟨a,ha,hspell⟩ := Option.map_eq_some_iff.mp hf
    obtain ⟨rfl,rfl⟩ := hpre a j r hspell
    refine ⟨rfl,u,Tile.Construction.Family.Family.mem_fibre.mpr ⟨hu,?_⟩,rfl⟩
    simpa only [Equiv.symm_apply_apply] using ha
  · rintro ⟨rfl,u,hu,rfl⟩
    obtain ⟨hs,hf⟩ := Tile.Construction.Family.Family.mem_fibre.mp hu
    apply Tile.Construction.Family.Family.mem_fibre.mpr
    refine ⟨(dlyComponent_mem j _).mpr ⟨u,hs,rfl⟩,?_⟩
    simp only [dlyRenderedTile_face,Equiv.symm_apply_apply,hf,Option.map_some,hlabel]

theorem dly_reset_live_fibre (j r : Fin 4) (μ : Mode) (p : Parity) (s : DState)
    (hs : (keyOf s).live = true) :
    (dlyComponent j).fibre ((Tile.Construction.Family.FrameAction.standard String).rotDir r ym)
      (some (framedQuery (.reset μ p (.live (keyOf s))) r)) =
    if j = r then
      {dlyRenderedTile r (Tile.Construction.Passes.Delay.Driver.headTile μ p s)} else ∅ := by
  classical
  ext t
  rw [dly_fibre_mem_iff (.reset μ p (.live (keyOf s))) (.resetStart μ p (.live (keyOf s)))
    (fun a j r h => dly_reset_live_preimage a j r μ p (keyOf s) hs h)
    (fun r => Tile.Construction.Passes.Delay.DepositBoundaryEncoding.boundary_reset μ p
        (.live (keyOf s)) r),
    Tile.Construction.Passes.Delay.ExitReceivers.delayFamily_reset_fibre μ p s hs]
  by_cases hj : j = r
  · subst j
    simp only [ite_true,Finset.mem_singleton,exists_eq_left,and_self,true_and]
    exact eq_comm
  · simp only [hj,ite_false,Finset.notMem_empty,false_and]

/-- Dormant queries remain empty on the reset receiving face even when
the source and query frames are initially unrelated. -/
theorem dly_dormant_reset_empty (j r : Fin 4) (μ : Mode) (p : Parity) (s : DState) :
    (dlyComponent j).fibre ((Tile.Construction.Family.FrameAction.standard String).rotDir r ym)
      (some (framedQuery (.reset μ p (.dormant s)) r)) = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro t ht
  obtain ⟨hs,hf⟩ := Tile.Construction.Family.Family.mem_fibre.mp ht
  obtain ⟨u,hu,rfl⟩ := (dlyComponent_mem j t).mp hs
  rw [dlyRenderedTile_face] at hf
  obtain ⟨g,hg,hspell⟩ := Option.map_eq_some_iff.mp hf
  obtain ⟨ν,q,token,rfl,rfl⟩ := dly_reset_shape g j r μ p (.dormant s) hspell
  simp only [Equiv.symm_apply_apply] at hg
  obtain ⟨k,rfl,hk⟩ := typed_reset_receiver_live u hu ν q token hg
  obtain ⟨hb,_⟩ := Tile.Construction.Passes.Delay.DepositSignature.dly_render_query_reflect
    (.resetStart ν q (.live k)) j j (.reset μ p (.dormant s)) hspell
  obtain ⟨_,_,hbad⟩ :=
      Tile.Construction.Passes.Delay.DepositBoundaryEncoding.resetSpell_live_reflect
    μ ν p q (.dormant s) k hk hb.symm
  cases hbad

theorem dlyRendered_not_E (j : Fin 4) (t : PhysicalTile 3 Tile.Construction.Passes.Delay.Core.Label)
    (hno : ∀ (e : Direction 3) (μ : Mode) (p : Parity) (ph : Nat) (b f z : Bool) (n : Nat),
      t e ≠ some (.route μ p (.deposit ph b f z) (.excursionEdge n))) :
    dlyRenderedTile j t ∉ Tile.Construction.Passes.Delay.DepositRepairStock.E := by
  intro ht
  obtain ⟨e,μ,p,ph,b,f,z,n,r,he⟩ := Tile.Construction.Passes.Delay.DepositSignature.E_has_dlyx _ ht
  rw [dlyRenderedTile_face] at he
  obtain ⟨g,hg,hspell⟩ := Option.map_eq_some_iff.mp he
  obtain ⟨rfl,_⟩ := dly_excursion_preimage g j r μ p ph b f z n hspell
  exact hno _ μ p ph b f z n hg

theorem idle_head_survives (j : Fin 4) (μ : Mode) (p : Parity) (s : DState) (ph : Nat)
    (hk : keyOf s = .idle ph) :
    dlyRenderedTile j (Tile.Construction.Passes.Delay.Driver.headTile μ p s) ∉
      Tile.Construction.Passes.Delay.DepositRepairStock.E := by
  have hlive : (keyOf s).live = true := by simp [hk,DKey.live]
  rw [Tile.Construction.Passes.Delay.ExitReceivers.headTile_eq_first μ p s hlive]
  apply dlyRendered_not_E
  intro e ν q phase b f z n h
  apply Tile.Construction.Passes.Delay.StructuralSerialReceivers.serialTile_ne_label
    (Tile.Construction.Passes.Delay.StructuralRouteGeometry.prefixPoints 31 0 (keyOf s)) (31,1,0)
    (.resetStart μ p (.live (keyOf s)))
        (Tile.Construction.Passes.Delay.StructuralRoutePrefix.prefixEdge μ p (keyOf s))
    (Tile.Construction.Passes.Delay.StructuralRoutePrefix.prefixFinal μ p (keyOf s))
    (Tile.Construction.Passes.Delay.StructuralRouteEntry.firstIndex 31 0 (keyOf s) hlive)
    (.route ν q (.deposit phase b f z) (.excursionEdge n))
    (by simp)
        (by intro n; simp [hk,Tile.Construction.Passes.Delay.StructuralRoutePrefix.prefixEdge]) ?_ e
        h
  intro d g hf he
  simp only [hk,Tile.Construction.Passes.Delay.StructuralRoutePrefix.prefixFinal,Option.some.injEq,
      Prod.mk.injEq] at hf
  obtain ⟨rfl,rfl⟩ := hf
  cases he

end Tile.Construction.Passes.Delay.DepositFBoundary



end

-- source: Tile.Construction.Passes.Delay.DepositRepairInternal
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.DepositRepairInternal

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.DepositProbeTailBoundary

open Tile.Construction.Passes.Delay.DepositCatalogForeign

open Tile.Construction.Passes.Delay.DepositRepairStock

attribute [local irreducible] Tile.Construction.Labels.Inventory.r5Inventory
    Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam

attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStrings
      Tile.Construction.Passes.Delay.DepositRepairLabels.oldLengths
      Tile.Construction.Passes.Delay.DepositRepairLabels.M

attribute [local irreducible] E N starInventory

theorem bangs_first : Tile.Construction.Passes.Delay.DepositRepairLabels.bangs.toList[0]? =
    some '!' := by
  simp only [Tile.Construction.Passes.Delay.DepositRepairLabels.bangs,String.toList_ofList,
      List.replicate_succ,
    List.getElem?_cons_zero]

theorem freshBase_first (a : Tile.Construction.Passes.Delay.DepositRepairLabels.Fields) :
    (Tile.Construction.Passes.Delay.DepositRepairLabels.freshBase a).toList[0]? = some '!' := by
  dsimp only [Tile.Construction.Passes.Delay.DepositRepairLabels.freshBase]
  apply char_append
  apply char_append
  exact bangs_first

theorem freshRendered_first (a : Tile.Construction.Passes.Delay.DepositRepairLabels.Fields)
    (j : Fin 4) :
    (Tile.Construction.Passes.Delay.DepositRepairLabels.freshRendered a j).toList[0]? =
        some '!' := by
  unfold Tile.Construction.Passes.Delay.DepositRepairLabels.freshRendered
      Tile.Construction.Family.F0DelayTagged.render
  split_ifs
  · exact freshBase_first a
  · apply char_append
    apply char_append
    exact freshBase_first a

/-- This does not assume that the queried old spelling occurs in stock.
It therefore also covers the empty dormant and final boundary queries. -/
theorem fresh_ne_query (a : Tile.Construction.Passes.Delay.DepositRepairLabels.Fields) (j r : Fin 4)
    (q : Query) :
    Tile.Construction.Passes.Delay.DepositRepairLabels.freshRendered a j ≠ framedQuery q r := by
  intro h
  have hh := freshRendered_first a j
  rw [framedQuery,render_eq_frame] at h
  rw [h,frame_char (querySpell q) r 0 'c' (query_char_zero q)] at hh
  contradiction

theorem mem_newFibre (e : Direction 3) (g : GluePort String) (t : PhysicalTile 3 String) :
    t ∈ newFibre e g ↔ t ∈ N ∧ t e = g := Finset.mem_filter

theorem newPoints_congr (a b : Params) (hk : key a = key b) :
    newPoints a = newPoints b := by
  dsimp only [newPoints]
  rw [hk]

theorem point_congr (xs ys : List Tile.Construction.Passes.Fan.StructuralGuide.Pt) (hs : xs = ys)
    (i : Fin xs.length) (j : Fin ys.length) (hi : i.val = j.val) :
    Tile.Construction.Passes.Delay.StructuralRoutePrefix.point xs i =
        Tile.Construction.Passes.Delay.StructuralRoutePrefix.point ys j := by
  subst ys
  obtain rfl := Fin.ext hi
  rfl

theorem prior_congr (xs ys : List Tile.Construction.Passes.Fan.StructuralGuide.Pt) (hs : xs = ys)
    (producer : Tile.Construction.Passes.Fan.StructuralGuide.Pt) (i : Fin xs.length)
        (j : Fin ys.length)
    (hi : i.val = j.val) :
    Tile.Construction.Passes.Delay.StructuralRoutePrefix.prior xs producer i =
      Tile.Construction.Passes.Delay.StructuralRoutePrefix.prior ys producer j := by
  subst ys
  obtain rfl := Fin.ext hi
  rfl

theorem newInputFace_congr (a b : Params) (i : Fin (newPoints a).length)
    (j : Fin (newPoints b).length) (hk : key a = key b) (hi : i.val = j.val) :
    newInputFace a i = newInputFace b j := by
  exact congrArg₂ Tile.Construction.Passes.Fan.StructuralGuide.toward
    (point_congr _ _ (newPoints_congr a b hk) i j hi)
    (prior_congr _ _ (newPoints_congr a b hk) _ i j hi)

/-- Control witnesses are retained in Params, but physical value
congruence needs only the data actually printed in the fresh labels. -/
theorem newTaggedTile_congr (a b : Params)
    (ia : Fin (newPoints a).length) (ib : Fin (newPoints b).length)
    (hμ : a.1 = b.1) (hp : a.2.1 = b.2.1) (hk : key a = key b)
    (hi : ia.val = ib.val) : newTaggedTile a ia = newTaggedTile b ib := by
  have hpts := newPoints_congr a b hk
  have hlen := congrArg List.length hpts
  have hf (n : Nat) : fields a n = fields b n := by
    unfold fields
    rw [hμ,hp,hk]
  have ht (m n : Nat) (hmn : m = n) : freshTag a m = freshTag b n := by
    subst n
    exact congrArg (fun f => (Tile.Construction.Passes.Delay.DepositRepairLabels.freshBase f,
                                (0 : Fin 4))) (hf m)
  have hin : newInput a ia = newInput b ib := by
    unfold newInput
    rw [hi]
    split_ifs
    · rw [hμ,hp,hk]
    · exact ht _ _ rfl
  have hout : newOutput a ia = newOutput b ib := by
    have hh : ia.val+1 < (newPoints a).length ↔ ib.val+1 < (newPoints b).length := by
      rw [hi,hlen]
    unfold newOutput
    by_cases ha : ia.val+1 < (newPoints a).length
    · have hb := hh.mp ha
      rw [dif_pos ha,dif_pos hb]
      apply congrArg some
      apply Prod.ext
      · exact congrArg₂ Tile.Construction.Passes.Fan.StructuralGuide.toward
          (point_congr _ _ hpts ia ib hi)
          (point_congr _ _ hpts ⟨ia.val+1,ha⟩ ⟨ib.val+1,hb⟩ (by dsimp; omega))
      · exact ht _ _ hi
    · have hb : ¬ ib.val+1 < (newPoints b).length := fun h => ha (hh.mpr h)
      rw [dif_neg ha,dif_neg hb,hμ,hp,hk]
  unfold newTaggedTile
  rw [newInputFace_congr a b ia ib hk hi,hin,hout]

theorem newTile_congr (a b : Params) (j : Fin 4)
    (ia : Fin (newPoints a).length) (ib : Fin (newPoints b).length)
    (hμ : a.1 = b.1) (hp : a.2.1 = b.2.1) (hk : key a = key b)
    (hi : ia.val = ib.val) : newTile a j ia = newTile b j ib := by
  exact congrArg (renderTile j) (newTaggedTile_congr a b ia ib hμ hp hk hi)

theorem newInputFace_first (a : Params) : newInputFace a (firstIndex a) = ym := by
  obtain ⟨rest,hr⟩ := newPoints_start a
  simp [newInputFace,firstIndex,Tile.Construction.Passes.Delay.StructuralRoutePrefix.point,
    Tile.Construction.Passes.Delay.StructuralRoutePrefix.prior,hr,
        Tile.Construction.Passes.Delay.DepositRepairGeometry.producer,
    Tile.Construction.Passes.Fan.StructuralGuide.toward,ym]

theorem render_freshTag (a : Params) (n : Nat) (j : Fin 4) :
    Tile.Construction.Family.F0DelayTagged.render ((Tile.Construction.Family.FrameAction.standard
        String).rotLabel j (freshTag a n)) =
      Tile.Construction.Passes.Delay.DepositRepairLabels.freshRendered (fields a n) j := by
  simp only [freshTag,Tile.Construction.Family.FrameAction.standard_rotLabel,
      Tile.Construction.Family.FrameAction.tagAdd,
    Equiv.coe_fn_mk,zero_add,Tile.Construction.Passes.Delay.DepositRepairLabels.freshRendered]

theorem serialPort_source {α : Type} (din : Direction 3) (input : α)
    (out : Option (Direction 3 × α)) (e : Direction 3) (g : α)
    (h : serialPort din input out e = some g) :
    (e = din ∧ input = g) ∨ (∃ d, out = some (d,g) ∧ e = d) := by
  unfold serialPort at h
  split_ifs at h with hin
  · exact Or.inl ⟨hin,Option.some.inj h⟩
  · cases ho : out with
    | none => simp only [ho] at h; cases h
    | some dg =>
      rcases dg with ⟨d,l⟩
      simp only [ho] at h
      split_ifs at h with hd
      · obtain rfl := Option.some.inj h
        exact Or.inr ⟨d,rfl,hd⟩

theorem newTile_first_input (a : Params) (j : Fin 4) :
    newTile a j (firstIndex a) ((Tile.Construction.Family.FrameAction.standard String).rotDir j
        ym) =
      some (framedQuery (.reset a.1 a.2.1 (.live (key a))) j) := by
  rw [newTile,renderTile_face]
  simp only [Equiv.symm_apply_apply]
  rw [← newInputFace_first a]
  simp only [newTaggedTile,serialPort_input,newInput,firstIndex,ite_true]
  exact congrArg some (Tile.Construction.Passes.Delay.DepositBoundaryEncoding.boundary_reset a.1
      a.2.1 (.live (key a)) j)

theorem frame_face_eq (j : Fin 4) (e d : Direction 3)
    (h : ((Tile.Construction.Family.FrameAction.standard String).rotDir j).symm e = d) :
    e = (Tile.Construction.Family.FrameAction.standard String).rotDir j d := by
  calc
    e = (Tile.Construction.Family.FrameAction.standard String).rotDir j
        (((Tile.Construction.Family.FrameAction.standard String).rotDir j).symm e) :=
      (Equiv.apply_symm_apply _ e).symm
    _ = (Tile.Construction.Family.FrameAction.standard String).rotDir j d := congrArg _ h

theorem frame_opposite (j : Fin 4) (e : Direction 3) :
    (Tile.Construction.Family.FrameAction.standard String).rotDir j e.opposite =
      ((Tile.Construction.Family.FrameAction.standard String).rotDir j e).opposite :=
  QuarterTurn.rotateDirection_opposite _ _

/-- Every face follows the actual serial constructor: its initial reset,
preceding fresh edge, current fresh output, or declared old final handoff. -/
theorem newTile_face_source (a : Params) (j : Fin 4) (i : Fin (newPoints a).length)
    (e : Direction 3) (g : String) (h : newTile a j i e = some g) :
    (i.val = 0 ∧ e = (Tile.Construction.Family.FrameAction.standard String).rotDir j
        (newInputFace a i) ∧
      g = Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered
          (.resetStart a.1 a.2.1 (.live (key a))) j) ∨
    (0 < i.val ∧ e = (Tile.Construction.Family.FrameAction.standard String).rotDir j
        (newInputFace a i) ∧
      g = Tile.Construction.Passes.Delay.DepositRepairLabels.freshRendered (fields a (i.val-1)) j) ∨
    (∃ hi : i.val+1 < (newPoints a).length,
      e = (Tile.Construction.Family.FrameAction.standard String).rotDir j (internalOut a i hi) ∧
      g = Tile.Construction.Passes.Delay.DepositRepairLabels.freshRendered (fields a i.val) j) ∨
    (∃ d l, ¬ i.val+1 < (newPoints a).length ∧
      Tile.Construction.Passes.Delay.StructuralRoutePrefix.prefixFinal a.1 a.2.1 (key a) =
          some (d,l) ∧
      e = (Tile.Construction.Family.FrameAction.standard String).rotDir j d ∧
      g = Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered l j) := by
  rw [newTile,renderTile_face] at h
  obtain ⟨raw,hraw,hspell⟩ := Option.map_eq_some_iff.mp h
  change serialPort (newInputFace a i) (newInput a i) (newOutput a i)
    (((Tile.Construction.Family.FrameAction.standard String).rotDir j).symm e) = some raw at hraw
  rcases serialPort_source _ _ _ _ _ hraw with hin | ⟨d,hout,hd⟩
  · have he := frame_face_eq j e (newInputFace a i) hin.1
    have hs : Tile.Construction.Family.F0DelayTagged.render
        ((Tile.Construction.Family.FrameAction.standard String).rotLabel j (newInput a i)) = g := by
      rw [hin.2]
      exact hspell
    by_cases hz : i.val = 0
    · left
      refine ⟨hz,he,?_⟩
      rw [newInput,if_pos hz] at hs
      exact hs.symm
    · right; left
      refine ⟨by omega,he,?_⟩
      rw [newInput,if_neg hz,render_freshTag] at hs
      exact hs.symm
  · by_cases hi : i.val+1 < (newPoints a).length
    · rw [newOutput,dif_pos hi] at hout
      have hp := Option.some.inj hout
      have hdir := congrArg Prod.fst hp
      have hlabel := congrArg Prod.snd hp
      dsimp only [Prod.snd] at hlabel
      right; right; left
      refine ⟨hi,frame_face_eq j e (internalOut a i hi) (hd.trans hdir.symm),?_⟩
      have hs : Tile.Construction.Family.F0DelayTagged.render
          ((Tile.Construction.Family.FrameAction.standard String).rotLabel j (freshTag a i.val)) =
              g := by
        rw [hlabel]
        exact hspell
      exact hs.symm.trans (render_freshTag a i.val j)
    · rw [newOutput,dif_neg hi] at hout
      obtain ⟨pair,hfinal,hpair⟩ := Option.map_eq_some_iff.mp hout
      have hdir := congrArg Prod.fst hpair
      have hlabel := congrArg Prod.snd hpair
      dsimp only [Prod.snd] at hlabel
      right; right; right
      refine ⟨pair.1,pair.2,hi,hfinal,frame_face_eq j e pair.1 (hd.trans hdir.symm),?_⟩
      have hs : Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered pair.2 j =
          g := by
        change Tile.Construction.Family.F0DelayTagged.render
          ((Tile.Construction.Family.FrameAction.standard String).rotLabel j
              (Tile.Construction.Family.F0DelayTagged.taggedSpell pair.2)) = g
        rw [hlabel]
        exact hspell
      exact hs.symm

/-- The boundary consumer needs only the two endpoint kinds or a fresh
internal label; both indexed fresh cases above retain their source frame. -/
theorem newTile_boundary_or_fresh (a : Params) (j : Fin 4) (i : Fin (newPoints a).length)
    (e : Direction 3) (g : String) (h : newTile a j i e = some g) :
    (i.val = 0 ∧ e = (Tile.Construction.Family.FrameAction.standard String).rotDir j
        (newInputFace a i) ∧
      g = Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered
          (.resetStart a.1 a.2.1 (.live (key a))) j) ∨
    (∃ n, g = Tile.Construction.Passes.Delay.DepositRepairLabels.freshRendered (fields a n) j) ∨
    (∃ d l, Tile.Construction.Passes.Delay.StructuralRoutePrefix.prefixFinal a.1 a.2.1 (key a) =
        some (d,l) ∧
      e = (Tile.Construction.Family.FrameAction.standard String).rotDir j d ∧
      g = Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered l j) := by
  rcases newTile_face_source a j i e g h with hreset | hprev | hnext | hfinal
  · exact Or.inl hreset
  · exact Or.inr (Or.inl ⟨i.val-1,hprev.2.2⟩)
  · obtain ⟨hi,_,hg⟩ := hnext
    exact Or.inr (Or.inl ⟨i.val,hg⟩)
  · obtain ⟨d,l,_,hf,he,hg⟩ := hfinal
    exact Or.inr (Or.inr ⟨d,l,hf,he,hg⟩)

end Tile.Construction.Passes.Delay.DepositRepairInternal



end

-- source: Tile.Construction.Orientation.SelectInput
section

set_option autoImplicit false

namespace Tile.Construction.Orientation.SelectInput

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Select.Select Tile.Construction.Native.SelectClassifier

open Tile.Construction.Labels.SelExhaustion

open Tile.Construction.Select.BondGraph Tile.Construction.Orientation.SelectOccurrence

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock Data.stock Data.rows

/-- A generic list search finds its unique satisfying member. No concrete
list or decision table is evaluated. -/
theorem find_unique {α : Type*} (p : α → Bool) (e : α) :
    ∀ l : List α, e ∈ l → p e = true →
      (∀ a, p a = true → a = e) → l.find? p = some e := by
  intro l
  induction l with
  | nil => intro hm _ _; cases hm
  | cons a l ih =>
      intro hm hp hu
      cases hpa : p a with
      | false =>
          have hm' : e ∈ l := by
            rcases List.mem_cons.mp hm with he | he
            · subst a
              rw [hpa] at hp
              cases hp
            · exact he
          simpa [List.find?_cons, hpa] using ih hm' hp hu
      | true =>
          have he : a = e := hu a hpa
          subst a
          simp only [List.find?_cons, hp]

/-- The existing routeDirection search returns the actual unit direction.
Injectivity is a coordinate argument, not a finite shape computation. -/
theorem routeDirection_nbr (p : Position 3) (e : Direction 3) :
    routeDirection p (nbr p e) = e := by
  have hu : ∀ d : Direction 3, decide (nbr p d = nbr p e) = true → d = e := by
    intro d hd
    have heq : nbr p d = nbr p e := of_decide_eq_true hd
    apply Direction.step_injective
    funext axis
    have h := congrFun heq axis
    simp only [nbr, Position.translate_apply] at h
    omega
  have hf := find_unique (fun d : Direction 3 => decide (nbr p d = nbr p e)) e
    (directions 3) (mem_directions e) (by simp) hu
  unfold routeDirection
  rw [hf] <;> rfl

/-- The source route direction is characterized by any proved unit step. -/
theorem routeDirection_eq_of_nbr (p q : Position 3) (e : Direction 3)
    (h : nbr p e = q) : routeDirection p q = e := by
  rw [← h]
  exact routeDirection_nbr p e

end Tile.Construction.Orientation.SelectInput



end

-- source: Tile.Construction.Passes.Delay.DepositOldBoundary
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.DepositOldBoundary

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.DepositProbeTailBoundary

open Tile.Construction.Passes.Delay.DepositCatalogForeign

open Tile.Construction.Passes.Delay.DepositCatalogSources

open Tile.Construction.Passes.Delay.DepositFBoundary

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock

attribute [local irreducible] Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam

attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStrings
      Tile.Construction.Passes.Delay.DepositRepairLabels.oldLengths
      Tile.Construction.Passes.Delay.DepositRepairLabels.M

theorem nonF_or_F (f : Tile.Construction.Labels.Inventory.Fam) : NonF f ∨ ∃ j, f = .f j := by
  cases f with
  | f j => exact Or.inr ⟨j,rfl⟩
  | _ => exact Or.inl trivial

theorem dly_query_frame (g : Tile.Construction.Passes.Delay.Core.Label) (j r : Fin 4) (q : Query)
    (h : Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered g j =
        framedQuery q r) : j = r := by
  cases q with
  | reset μ p token => obtain ⟨_,_,_,_,hj⟩ := dly_reset_shape g j r μ p token h; exact hj
  | tail μ p key => exact (dly_tail_preimage g j r μ p key h).2
  | excursion μ p ph b f z n => exact (dly_excursion_preimage g j r μ p ph b f z n h).2

theorem dly_component_query_frame (j r : Fin 4) (q : Query) (t : PhysicalTile 3 String)
    (ht : t ∈ (dlyComponent j).stock) (e : Direction 3)
    (h : t e = some (framedQuery q r)) : j = r := by
  obtain ⟨u,_,rfl⟩ := (dlyComponent_mem j t).mp ht
  rw [dlyRenderedTile_face] at h
  obtain ⟨g,_,hg⟩ := Option.map_eq_some_iff.mp h
  exact dly_query_frame g j r q hg

/-- Every actual old boundary query is supported only in its normalized
DELAY component frame, after all catalogue families have been classified. -/
theorem U0_query_fibre (q : Query) (r : Fin 4) (e : Direction 3) :
    Tile.Construction.Labels.Inventory.r5Inventory.fibre e (some (framedQuery q r)) =
      (dlyComponent r).fibre e (some (framedQuery q r)) := by
  apply Finset.ext
  intro t
  constructor
  · intro ht
    obtain ⟨hs,hface⟩ := (Tile.Construction.Family.Inventory.mem_fibre
        (I := Tile.Construction.Labels.Inventory.r5Inventory) (t := t)).mp ht
    obtain ⟨f,hf⟩ := (Tile.Construction.Family.Inventory.mem_stock
        (I := Tile.Construction.Labels.Inventory.r5Inventory) (t := t)).mp hs
    rcases nonF_or_F f with hn | ⟨j,rfl⟩
    · have hempty := (nonF_foreign f hn).1 q r e
      have hm : t ∈ (Tile.Construction.Labels.Inventory.r5Inventory.family f).fibre e
          (some (framedQuery q r)) :=
        Tile.Construction.Family.Family.mem_fibre.mpr ⟨hf,hface⟩
      rw [hempty] at hm
      exact False.elim (Finset.notMem_empty t hm)
    · have hm : t ∈ (Tile.Construction.Family.F0.family j).fibre e (some (framedQuery q r)) :=
        Tile.Construction.Family.Family.mem_fibre.mpr ⟨hf,hface⟩
      rw [F_query_fibre] at hm
      obtain ⟨hd,hg⟩ := Tile.Construction.Family.Family.mem_fibre.mp hm
      obtain rfl := dly_component_query_frame j r q t hd e hg
      exact hm
  · intro ht
    have hm : t ∈ (Tile.Construction.Family.F0.family r).fibre e (some (framedQuery q r)) := by
      rw [F_query_fibre]
      exact ht
    obtain ⟨hs,hface⟩ := (Tile.Construction.Family.Family.mem_fibre
        (F := Tile.Construction.Family.F0.family r) (t := t)).mp hm
    exact (Tile.Construction.Family.Inventory.mem_fibre
        (I := Tile.Construction.Labels.Inventory.r5Inventory) (t := t)).mpr
      ⟨(Tile.Construction.Family.Inventory.mem_stock (I :=
          Tile.Construction.Labels.Inventory.r5Inventory) (t := t)).mpr
        ⟨Tile.Construction.Labels.Inventory.Fam.f r,hs⟩,hface⟩

theorem U5_query_fibre (q : Query) (r : Fin 4) (e : Direction 3) :
    Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam.fibre e (some (framedQuery q r)) =
      (dlyComponent r).fibre e (some (framedQuery q r)) := by
  rw [Tile.Construction.Passes.Delay.DepositProbeTailBoundary.U5_fibre_query,U0_query_fibre]

theorem U5_reset_live_fibre (r : Fin 4) (μ : Mode) (p : Parity) (s : DState)
    (hs : (keyOf s).live = true) :
    Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam.fibre
        ((Tile.Construction.Family.FrameAction.standard String).rotDir r ym)
      (some (framedQuery (.reset μ p (.live (keyOf s))) r)) =
      {dlyRenderedTile r (Tile.Construction.Passes.Delay.Driver.headTile μ p s)} := by
  rw [U5_query_fibre,dly_reset_live_fibre r r μ p s hs]
  simp

theorem U5_dormant_reset_empty (r : Fin 4) (μ : Mode) (p : Parity) (s : DState) :
    Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam.fibre
        ((Tile.Construction.Family.FrameAction.standard String).rotDir r ym)
      (some (framedQuery (.reset μ p (.dormant s)) r)) = ∅ := by
  rw [U5_query_fibre,dly_dormant_reset_empty]

theorem deposit_head_deleted (r : Fin 4) (μ : Mode) (p : Parity) (s : DState)
    (ph : Nat) (b f z : Bool) (hk : keyOf s = .deposit ph b f z) :
    dlyRenderedTile r (Tile.Construction.Passes.Delay.Driver.headTile μ p s) ∈
        Tile.Construction.Passes.Delay.DepositRepairStock.E := by
  have hlive : (keyOf s).live = true := by simp [hk,DKey.live]
  rw [Tile.Construction.Passes.Delay.ExitReceivers.headTile_eq_first μ p s hlive]
  let a : Tile.Construction.Passes.Delay.DepositRepairStock.Params := (μ,p,⟨s,ph,b,f,z,hk⟩)
  apply (Tile.Construction.Passes.Delay.DepositRepairStock.mem_E_iff _).mpr
  exact ⟨a,r,Tile.Construction.Passes.Delay.StructuralRouteEntry.firstIndex 31 0 (keyOf s) hlive,
      rfl⟩

end Tile.Construction.Passes.Delay.DepositOldBoundary



end

-- source: Tile.Construction.Passes.Delay.DepositRepairFibres
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.DepositRepairFibres

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.DepositProbeTailBoundary

open Tile.Construction.Passes.Delay.DepositCatalogForeign

open Tile.Construction.Passes.Delay.DepositRepairStock

open Tile.Construction.Passes.Delay.DepositRepairInternal

attribute [local irreducible] Tile.Construction.Labels.Inventory.r5Inventory
    Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam

attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStrings
      Tile.Construction.Passes.Delay.DepositRepairLabels.oldLengths
      Tile.Construction.Passes.Delay.DepositRepairLabels.M

attribute [local irreducible] E N starInventory

theorem star_fibre (e : Direction 3) (g : GluePort String) :
    starInventory.fibre e g =
      (Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam.fibre e g \ E) ∪
          newFibre e g := by
  ext t
  simp only [Tile.Construction.Family.Inventory.mem_fibre,mem_star_iff,Finset.mem_union,
      Finset.mem_sdiff,mem_newFibre]
  tauto

theorem key_live (a : Params) : (key a).live = true := by
  obtain ⟨ph,b,f,z,hk⟩ := key_deposit a
  simp only [hk,DKey.live]

theorem final_no_reset (a : Params) (d : Direction 3)
    (l : Tile.Construction.Passes.Delay.Core.Label)
    (hf : Tile.Construction.Passes.Delay.StructuralRoutePrefix.prefixFinal a.1 a.2.1 (key a) =
        some (d,l))
    (μ : Mode) (p : Parity) (token : Tile.Construction.Passes.Delay.Core.ResetToken) :
    l ≠ .resetStart μ p token := by
  obtain ⟨ph,b,f,z,hk⟩ := key_deposit a
  cases z <;> simp only [Tile.Construction.Passes.Delay.StructuralRoutePrefix.prefixFinal,hk]
                  at hf <;>
    cases hf <;> simp

/-- The new deposit head is the complete fresh-prefix receiver of its
live reset label. Control witnesses with the same printed key coalesce. -/
theorem N_reset_fibre (a : Params) (r : Fin 4) :
    newFibre ((Tile.Construction.Family.FrameAction.standard String).rotDir r ym)
      (some (framedQuery (.reset a.1 a.2.1 (.live (key a))) r)) =
      {newTile a r (firstIndex a)} := by
  ext t
  constructor
  · intro ht
    obtain ⟨hs,hface⟩ := (mem_newFibre _ _ t).mp ht
    obtain ⟨b,j,i,rfl⟩ := (mem_N_iff t).mp hs
    rcases newTile_boundary_or_fresh b j i _ _ hface with
      ⟨hi,_,hspell⟩ | ⟨n,hfresh⟩ | ⟨d,l,hf,_,hspell⟩
    · obtain ⟨hg,hj⟩ := Tile.Construction.Passes.Delay.DepositFBoundary.dly_reset_live_preimage
        (.resetStart b.1 b.2.1 (.live (key b))) j r a.1 a.2.1 (key a) (key_live a) hspell.symm
      have heq : b.1 = a.1 ∧ b.2.1 = a.2.1 ∧ key b = key a := by
        simpa only [Tile.Construction.Passes.Delay.Core.Label.resetStart.injEq,
          Tile.Construction.Passes.Delay.Core.ResetToken.live.injEq] using hg
      subst j
      exact Finset.mem_singleton.mpr
        (newTile_congr b a r i (firstIndex a) heq.1 heq.2.1 heq.2.2 hi)
    · exact False.elim (fresh_ne_query (fields b n) j r
        (.reset a.1 a.2.1 (.live (key a))) hfresh.symm)
    · obtain ⟨hg,_⟩ := Tile.Construction.Passes.Delay.DepositFBoundary.dly_reset_live_preimage
        l j r a.1 a.2.1 (key a) (key_live a) hspell.symm
      exact False.elim (final_no_reset b d l hf _ _ _ hg)
  · intro ht
    obtain rfl := Finset.mem_singleton.mp ht
    apply (mem_newFibre _ _ _).mpr
    exact ⟨(mem_N_iff _).mpr ⟨a,r,firstIndex a,rfl⟩,newTile_first_input a r⟩

theorem N_idle_reset_empty (r : Fin 4) (μ : Mode) (p : Parity) (ph : Nat) :
    newFibre ((Tile.Construction.Family.FrameAction.standard String).rotDir r ym)
      (some (framedQuery (.reset μ p (.live (.idle ph))) r)) = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro t ht
  obtain ⟨hs,hface⟩ := (mem_newFibre _ _ t).mp ht
  obtain ⟨a,j,i,rfl⟩ := (mem_N_iff t).mp hs
  rcases newTile_boundary_or_fresh a j i _ _ hface with
    ⟨_,_,hspell⟩ | ⟨n,hfresh⟩ | ⟨d,l,hf,_,hspell⟩
  · obtain ⟨hg,_⟩ := Tile.Construction.Passes.Delay.DepositFBoundary.dly_reset_live_preimage
      (.resetStart a.1 a.2.1 (.live (key a))) j r μ p (.idle ph) rfl hspell.symm
    have hk : key a = .idle ph :=
      Tile.Construction.Passes.Delay.Core.ResetToken.live.inj
          (Tile.Construction.Passes.Delay.Core.Label.resetStart.inj hg).2.2
    obtain ⟨phase,b,f,z,hdep⟩ := key_deposit a
    rw [hk] at hdep
    cases hdep
  · exact fresh_ne_query (fields a n) j r (.reset μ p (.live (.idle ph))) hfresh.symm
  · obtain ⟨hg,_⟩ := Tile.Construction.Passes.Delay.DepositFBoundary.dly_reset_live_preimage l j r μ
      p (.idle ph) rfl hspell.symm
    exact final_no_reset a d l hf μ p (.live (.idle ph)) hg

theorem N_dormant_reset_empty (r : Fin 4) (μ : Mode) (p : Parity) (s : DState) :
    newFibre ((Tile.Construction.Family.FrameAction.standard String).rotDir r ym)
      (some (framedQuery (.reset μ p (.dormant s)) r)) = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro t ht
  obtain ⟨hs,hface⟩ := (mem_newFibre _ _ t).mp ht
  obtain ⟨a,j,i,rfl⟩ := (mem_N_iff t).mp hs
  rcases newTile_boundary_or_fresh a j i _ _ hface with
    ⟨_,_,hspell⟩ | ⟨n,hfresh⟩ | ⟨d,l,hf,_,hspell⟩
  · obtain ⟨hb,_⟩ := Tile.Construction.Passes.Delay.DepositSignature.dly_render_query_reflect
      (.resetStart a.1 a.2.1 (.live (key a))) j r (.reset μ p (.dormant s)) hspell.symm
    obtain ⟨_,_,hbad⟩ :=
        Tile.Construction.Passes.Delay.DepositBoundaryEncoding.resetSpell_live_reflect
      μ a.1 p a.2.1 (.dormant s) (key a) (key_live a) hb.symm
    cases hbad
  · exact fresh_ne_query (fields a n) j r (.reset μ p (.dormant s)) hfresh.symm
  · obtain ⟨ν,q,token,hg,_⟩ := Tile.Construction.Passes.Delay.DepositFBoundary.dly_reset_shape l j r
      μ p (.dormant s) hspell.symm
    exact final_no_reset a d l hf ν q token hg

theorem star_singleton_retained (e : Direction 3) (g : GluePort String)
    (t : PhysicalTile 3 String)
    (hold : Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam.fibre e g = {t})
        (hsurvive : t ∉ E)
    (hnew : newFibre e g = ∅) : starInventory.fibre e g = {t} := by
  rw [star_fibre,hold,hnew,Finset.union_empty]
  ext u
  simp only [Finset.mem_sdiff,Finset.mem_singleton]
  constructor
  · exact fun h => h.1
  · intro h
    subst u
    exact ⟨rfl,hsurvive⟩

/-- A live deposit reset replaces exactly its deleted old head by the
first actual new prefix type. -/
theorem deposit_reset_fibre (a : Params) (r : Fin 4) :
    starInventory.fibre ((Tile.Construction.Family.FrameAction.standard String).rotDir r ym)
      (some (framedQuery (.reset a.1 a.2.1 (.live (key a))) r)) =
      {newTile a r (firstIndex a)} := by
  have hold := Tile.Construction.Passes.Delay.DepositOldBoundary.U5_reset_live_fibre r a.1 a.2.1
      a.2.2.val (key_live a)
  change Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam.fibre
      ((Tile.Construction.Family.FrameAction.standard String).rotDir r ym)
    (some (framedQuery (.reset a.1 a.2.1 (.live (key a))) r)) =
    {Tile.Construction.Passes.Delay.DepositFBoundary.dlyRenderedTile r
      (Tile.Construction.Passes.Delay.Driver.headTile a.1 a.2.1 a.2.2.val)} at hold
  obtain ⟨ph,b,f,z,hk⟩ := key_deposit a
  have hdel := Tile.Construction.Passes.Delay.DepositOldBoundary.deposit_head_deleted r a.1 a.2.1
      a.2.2.val ph b f z hk
  have he : {Tile.Construction.Passes.Delay.DepositFBoundary.dlyRenderedTile r
      (Tile.Construction.Passes.Delay.Driver.headTile a.1 a.2.1 a.2.2.val)} \ E = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro t ht
    obtain ⟨ht,hn⟩ := Finset.mem_sdiff.mp ht
    obtain rfl := Finset.mem_singleton.mp ht
    exact hn hdel
  rw [star_fibre,hold,N_reset_fibre,he,Finset.empty_union]

theorem idle_reset_fibre (r : Fin 4) (μ : Mode) (p : Parity) (s : DState) (ph : Nat)
    (hk : keyOf s = .idle ph) :
    starInventory.fibre ((Tile.Construction.Family.FrameAction.standard String).rotDir r ym)
      (some (framedQuery (.reset μ p (.live (keyOf s))) r)) =
      {Tile.Construction.Passes.Delay.DepositFBoundary.dlyRenderedTile r
          (Tile.Construction.Passes.Delay.Driver.headTile μ p s)} := by
  apply star_singleton_retained
  · exact Tile.Construction.Passes.Delay.DepositOldBoundary.U5_reset_live_fibre r μ p s
      (by simp [hk,DKey.live])
  · exact Tile.Construction.Passes.Delay.DepositFBoundary.idle_head_survives r μ p s ph hk
  · rw [hk]
    exact N_idle_reset_empty r μ p ph

theorem dormant_reset_empty (r : Fin 4) (μ : Mode) (p : Parity) (s : DState) :
    starInventory.fibre ((Tile.Construction.Family.FrameAction.standard String).rotDir r ym)
      (some (framedQuery (.reset μ p (.dormant s)) r)) = ∅ := by
  rw [star_fibre,Tile.Construction.Passes.Delay.DepositOldBoundary.U5_dormant_reset_empty,
      N_dormant_reset_empty]
  simp

end Tile.Construction.Passes.Delay.DepositRepairFibres



end

-- source: Tile.Construction.Orientation.Projection
section

set_option autoImplicit false

namespace Tile.Construction.Orientation.Projection

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace

open Tile.Checker.TreeStock

open Tile.Construction.Passes.Out.OutgoingSource.PaperStatic

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
      Tile.Construction.Platform.Construction.simulator

/-- Positive R5 contact carries one common, nonblank physical label. -/
theorem positive_faces (u v : PhysicalTile 3 String) (e : Direction 3)
    (h : 0 < bondStrength Tile.Construction.Platform.TileNumbering.glue.interactionLaw u v e) :
    ∃ label : String, u e = some label ∧ v e.opposite = some label := by
  change 0 < Tile.Construction.Platform.TileNumbering.glue.bond (u e) (v e.opposite) at h
  obtain ⟨label,hu,hv,_⟩ := (GluePhysics.bond_pos_iff _ _ _).mp h
  exact ⟨label,hu,hv⟩

section Projection

variable {Source : Type}
    (sourceTile : Source → Tile.Construction.Passes.Out.OutgoingSource.PaperStatic.Tile)
  (sourcePred : Source → Direction 3)

end Projection

end Tile.Construction.Orientation.Projection



end

-- source: Tile.Construction.Arm.Parents
section

set_option autoImplicit false

namespace Tile.Construction.Arm.Parents

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Checker.FiniteSingletonTrace (PhysicalMove PhysicalTile)

open Tile.Construction.Passes.Out.OutgoingSource (NativeFrame StringMove SourcePiece WordVersion Engine bitRun plainTile)

open Tile.Construction.Intake.DeliveryLinks (Move SLink Serial Linked)

open Tile.Construction.Passes.Out.OutgoingSource.Dispatch (Root CbpExit)

open Tile.Construction.Select.PrefixEffect (OutputPath)

noncomputable section

namespace Travel

open Tile.Construction.Passes.Lift.PaintChain

open Tile.Checker.TreeStock (pos xm xp ym yp zm zp)

open Tile.Construction.Family.SelectKeyedRoute (Port tailStep)

open Tile.Construction.Passes.Lift.Lift1J (relabel relabelMove)

end Travel

/-- The exact DELAY station ends at its full fork tile. -/
theorem delay_station_last (mode : Tile.Construction.Passes.Delay.Control.Mode)
    (p : Tile.Construction.Passes.Delay.Control.Parity)
        (s : Tile.Construction.Passes.Delay.Control.DState) (b : Bool) :
    (Tile.Construction.Passes.Delay.Station.stationPiece mode p s b).getLast?=
      some (Tile.Checker.TreeStock.pos 31 1 0,Tile.Construction.Passes.Delay.Station.forkTile mode p
          s b) := by
  simp only [Tile.Construction.Passes.Delay.Station.stationPiece,List.getLast?_append,
      List.getLast?_singleton,
    Option.some_or]

namespace NegativeShear

open Tile.Checker.TreeStock (pos yp ym zp zm)

end NegativeShear

end

end Tile.Construction.Arm.Parents



end

-- source: Tile.Construction.Orientation.Delay
section

set_option autoImplicit false

namespace Tile.Construction.Orientation.Delay

noncomputable section

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.Control Tile.Construction.Passes.Delay.Core

open Tile.Construction.Passes.Delay.StructuralRouteGeometry

open Tile.Construction.Passes.Delay.StructuralRoutePrefix

open Tile.Construction.Passes.Delay.StructuralRouteContinuation

open Tile.Construction.Passes.Delay.StructuralRouteRoles

open Tile.Construction.Passes.Delay.PrefixReceivers Tile.Construction.Passes.Delay.SegmentGeometry

open Tile.Construction.Passes.Delay.HeadGeometry

open Tile.Construction.Passes.Delay.Stage.J (refDly refDly_tileSet refDly_pos)

open Tile.Construction.Passes.Delay.DepositFBoundary (dlyRenderedTile dlyRenderedTile_face)

open Tile.Construction.Passes.Delay.DepositRepairStock (starInventory)

open Tile.Construction.Passes.Out.OutgoingSource.PaperStatic (nonblankStock)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
      Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

theorem xm_opp : xm.opposite = xp := rfl

theorem yp_opp : yp.opposite = ym := rfl

theorem zp_ne_xm : zp ≠ xm := by decide

theorem zp_ne_xp : zp ≠ xp := by decide

theorem zm_ne_xp : zm ≠ xp := by decide

theorem zp_ne_zm : zp ≠ zm := by decide

theorem native_mem (s : NativeSrc) :
    nativeTile s ∈ Tile.Construction.Passes.Delay.Inventory.delayFamily.stock := by
  apply (Tile.Construction.Passes.Delay.Inventory.mem_delayFamily_stock_iff _).mpr
  cases s with
  | inl i => exact Or.inl (Tile.Construction.Family.Family.gen_mem_stock
      Tile.Construction.Passes.Delay.Station.stationFamily i)
  | inr i => exact Or.inr (Tile.Construction.Family.Family.gen_mem_stock
      Tile.Construction.Passes.Delay.StructuralRouteRoles.routeFamily i)

theorem station_input_of_geometry (μ : Mode) (p : Parity) (s : DState) (b : Bool)
    (i : Fin (stationList μ p s b).length) (d : Direction 3)
    (h : nbr ((stationList μ p s b)[i.val]'i.isLt).1 d =
      stationPrior μ p s b i) : stationInput μ p s b i = d :=
  Tile.Construction.Orientation.SelectInput.routeDirection_eq_of_nbr _ _ _ h

theorem station_route (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    RouteOK refDly (canonicalIndex refDly.tileSet)
      (Tile.Construction.Passes.Delay.StationRoute.stationInitial μ p s b false)
      (stationList μ p s b) := by
  have h := Tile.Construction.Passes.Delay.StationRoute.wholeStation_route
    refDly refDly_tileSet refDly_pos μ p s b false
  rw [Tile.Construction.Passes.Delay.StationRoute.wholeStation_template] at h
  exact h

theorem route_step_at {L : Type} [DecidableEq L]
    (S : System 3 L) (index : PortIndex 3 L) (i : Nat) :
    ∀ (A : Finset (Position 3)) (xs : List (PhysicalMove 3 L)),
      RouteOK S index A xs → ∀ hi : i + 1 < xs.length,
      ∃ d, LocalStepOK S index
        (Tile.Construction.Passes.Delay.IndexedRoute.occupiedAfter A (xs.take i))
        ⟨xs[i]'(by omega), d, xs[i + 1]'hi⟩ := by
  induction i with
  | zero =>
      intro A xs route bound
      cases xs with
      | nil => simp at bound
      | cons a xs =>
          cases xs with
          | nil => simp at bound
          | cons b rest =>
              simpa only [List.take_zero, Tile.Construction.Passes.Delay.IndexedRoute.occupiedAfter,
                List.foldl_nil, Nat.zero_add, List.getElem_cons_succ,
                List.getElem_cons_zero] using route.1
  | succ i ih =>
      intro A xs route bound
      cases xs with
      | nil => simp at bound
      | cons a xs =>
          cases xs with
          | nil => simp at bound
          | cons b rest =>
              have hbound : i + 1 < (b :: rest).length := by
                simp only [List.length_cons] at bound ⊢
                omega
              obtain ⟨d, step⟩ := ih (insert a.1 A) (b :: rest) route.2 hbound
              refine ⟨d, ?_⟩
              simpa only
                  [List.take_succ_cons, Tile.Construction.Passes.Delay.IndexedRoute.occupiedAfter,
                List.foldl_cons, List.getElem_cons_succ] using step

theorem station_step (μ : Mode) (p : Parity) (s : DState) (b : Bool)
    (i : Nat) (hi : i + 1 < (stationList μ p s b).length) :
    ∃ d, LocalStepOK refDly (canonicalIndex refDly.tileSet)
      (Tile.Construction.Passes.Delay.IndexedRoute.occupiedAfter
        (Tile.Construction.Passes.Delay.StationRoute.stationInitial μ p s b false)
        ((stationList μ p s b).take i))
      ⟨(stationList μ p s b)[i]'(by omega), d,
        (stationList μ p s b)[i + 1]'hi⟩ :=
  route_step_at refDly (canonicalIndex refDly.tileSet) i _ _
    (station_route μ p s b) hi

theorem station_input_zero (μ : Mode) (p : Parity) (s : DState) (b : Bool)
    (h : 0 < (stationList μ p s b).length) :
    stationInput μ p s b ⟨0,h⟩ = zm := by
  apply station_input_of_geometry
  funext axis
  fin_cases axis <;> rfl

theorem station_input_of_step (μ : Mode) (p : Parity) (s : DState) (b : Bool)
    (i : Nat) (hi : i + 1 < (stationList μ p s b).length)
    (d : Direction 3) (A : Finset (Position 3))
    (step : LocalStepOK refDly (canonicalIndex refDly.tileSet) A
      ⟨(stationList μ p s b)[i]'(by omega), d,
        (stationList μ p s b)[i + 1]'hi⟩) :
    stationInput μ p s b ⟨i + 1,hi⟩ = d.opposite := by
  apply station_input_of_geometry
  have hn : i + 1 ≠ 0 := by omega
  simp only [stationPrior, hn, dite_false, Nat.add_sub_cancel]
  rw [← step.1, nbr_nbr_opposite]

theorem station_hin (μ : Mode) (p : Parity) (s : DState) (b : Bool)
    (i : Fin (stationList μ p s b).length) :
    (((stationList μ p s b)[i.val]'i.isLt).2
      (stationInput μ p s b i)).isSome = true := by
  by_cases hz : i.val = 0
  · have h0 : 0 < (stationList μ p s b).length := by have := i.isLt; omega
    have he : i = ⟨0,h0⟩ := Fin.ext hz
    subst i
    rw [station_input_zero]
    rfl
  · have hi : i.val - 1 + 1 < (stationList μ p s b).length := by
      have := i.isLt
      omega
    obtain ⟨d, step⟩ := station_step μ p s b (i.val - 1) hi
    have hidx : i.val - 1 + 1 = i.val := by omega
    have hin : stationInput μ p s b i = d.opposite := by
      have h := station_input_of_step μ p s b (i.val - 1) hi d _ step
      simpa only [hidx] using h
    rw [hin]
    have hm : ((stationList μ p s b)[i.val - 1 + 1]'hi).2 ∈
        incomingTiles refDly ((stationList μ p s b)[i.val - 1]'(by omega)).2 d := by
      rw [← indexedIncoming_eq_incomingTiles refDly
        (canonicalIndex refDly.tileSet) (canonicalIndex_checkB refDly.tileSet)]
      rw [step.2.2.1]
      exact Finset.mem_singleton_self _
    have he := (Tile.Construction.Native.RotatedRef.pos_bond_iff refDly.glue refDly_pos _ _).mp
      (mem_incomingTiles.mp hm).2
    have hsome : ((((stationList μ p s b)[i.val - 1 + 1]'hi).2)
        d.opposite).isSome = true := by
      rw [he.1]
      exact he.2
    simpa only [hidx] using hsome

theorem station_input_en (μ : Mode) (p : Parity) (s : DState) (b : Bool)
    (h : 4 < (stationList μ p s b).length) :
    stationInput μ p s b ⟨4,h⟩ = xm := by
  apply station_input_of_geometry
  funext axis
  fin_cases axis <;> rfl

theorem lu_index_input (μ : Mode) (p : Parity) (s : DState) :
    nativeInput (.inl (lu_index μ p s)) = zm :=
  station_input_zero μ p s false _

theorem station_input_neighbor (μ : Mode) (p : Parity) (s : DState) (b : Bool)
    (i : Fin (stationList μ p s b).length) :
    nbr ((stationList μ p s b)[i.val]'i.isLt).1 (stationInput μ p s b i) =
      stationPrior μ p s b i := by
  by_cases hz : i.val = 0
  · have h0 : 0 < (stationList μ p s b).length := by have := i.isLt; omega
    have he : i = ⟨0,h0⟩ := Fin.ext hz
    subst i
    rw [station_input_zero]
    funext axis
    fin_cases axis <;> rfl
  · have hi : i.val - 1 + 1 < (stationList μ p s b).length := by
      have := i.isLt
      omega
    obtain ⟨d, step⟩ := station_step μ p s b (i.val - 1) hi
    have hidx : i.val - 1 + 1 = i.val := by omega
    have hp : nbr ((stationList μ p s b)[i.val]'i.isLt).1 d.opposite =
        stationPrior μ p s b i := by
      simp only [stationPrior, hz, dite_false]
      have h := congrArg (fun q => nbr q d.opposite) step.1
      rw [nbr_nbr_opposite] at h
      simpa only [hidx] using h.symm
    rw [station_input_of_geometry μ p s b i d.opposite hp]
    exact hp

theorem station_prior_occupied (μ : Mode) (p : Parity) (s : DState) (b : Bool)
    (i : Fin (stationList μ p s b).length) :
    stationPrior μ p s b i ∈ Tile.Construction.Passes.Delay.IndexedRoute.occupiedAfter
      (Tile.Construction.Passes.Delay.StationRoute.stationInitial μ p s b false)
      ((stationList μ p s b).take i.val) := by
  apply (Tile.Construction.Passes.Delay.IndexedRoute.mem_occupiedAfter _ _ _).mpr
  by_cases hz : i.val = 0
  · left
    simp [stationPrior, hz, Tile.Construction.Passes.Delay.StationRoute.stationInitial,
      Tile.Construction.Passes.Delay.Driver.driver]
  · right
    have hprev : i.val - 1 <
        ((stationList μ p s b).take i.val).length := by
      rw [List.length_take]
      have := i.isLt
      omega
    have hm : ((stationList μ p s b).take i.val)[i.val - 1]'hprev ∈
        (stationList μ p s b).take i.val := List.getElem_mem hprev
    have hm' : (stationList μ p s b)[i.val - 1]'(by have := i.isLt; omega) ∈
        (stationList μ p s b).take i.val := by
      simpa only [List.getElem_take] using hm
    apply List.mem_map.mpr
    refine ⟨_, hm', ?_⟩
    simp only [stationPrior, hz, dite_false]

theorem station_forward_distinct (μ : Mode) (p : Parity) (s : DState) (b : Bool)
    (i : Nat) (hi : i + 1 < (stationList μ p s b).length) (d : Direction 3)
    (step : LocalStepOK refDly (canonicalIndex refDly.tileSet)
      (Tile.Construction.Passes.Delay.IndexedRoute.occupiedAfter
        (Tile.Construction.Passes.Delay.StationRoute.stationInitial μ p s b false)
        ((stationList μ p s b).take i))
      ⟨(stationList μ p s b)[i]'(by omega), d,
        (stationList μ p s b)[i + 1]'hi⟩) :
    stationInput μ p s b ⟨i,by omega⟩ ≠ d := by
  intro hd
  have hp := station_input_neighbor μ p s b ⟨i,by omega⟩
  rw [hd, step.1] at hp
  apply step.2.1
  rw [hp]
  exact station_prior_occupied μ p s b ⟨i,by omega⟩

theorem station_position_injective (μ : Mode) (p : Parity) (s : DState) (b : Bool)
    (i j : Fin (stationList μ p s b).length)
    (heq : ((stationList μ p s b)[i.val]'i.isLt).1 =
      ((stationList μ p s b)[j.val]'j.isLt).1) : i = j := by
  apply Fin.ext
  have hn : ((stationList μ p s b).map Prod.fst).Nodup := by
    simpa only [Tile.Construction.Passes.Delay.StationRoute.wholeStation_template,
      Tile.Construction.Passes.Delay.Driver.driver,
          Tile.Construction.Passes.Delay.Driver.localMoves]
      using Tile.Construction.Passes.Delay.StationRoute.wholeStation_nodup μ p s b
  apply (hn.getElem_inj_iff
    (hi := by simpa only [List.length_map] using i.isLt)
    (hj := by simpa only [List.length_map] using j.isLt)).mp
  rw [List.getElem_map, List.getElem_map]
  exact heq

theorem station_input_at_lu (μ : Mode) (p : Parity) (s : DState) (b : Bool)
    (i : Fin (stationList μ p s b).length)
    (hp : ((stationList μ p s b)[i.val]'i.isLt).1 = pos (-1) 1 1) :
    stationInput μ p s b i = zm := by
  have h0 : 0 < (stationList μ p s b).length := by
    have := station_length_ge_eight μ p s b
    omega
  have he : i = ⟨0,h0⟩ :=
    station_position_injective μ p s b i ⟨0,h0⟩ hp
  subst i
  exact station_input_zero μ p s b h0

theorem station_input_at_en (μ : Mode) (p : Parity) (s : DState) (b : Bool)
    (i : Fin (stationList μ p s b).length)
    (hp : ((stationList μ p s b)[i.val]'i.isLt).1 = pos 2 1 0) :
    stationInput μ p s b i = xm := by
  have h4 : 4 < (stationList μ p s b).length := by
    have := station_length_ge_eight μ p s b
    omega
  have he : i = ⟨4,h4⟩ :=
    station_position_injective μ p s b i ⟨4,h4⟩ hp
  subst i
  exact station_input_en μ p s b h4

theorem guide_last_decomposition (μ : Mode) (p : Parity) (s : DState) :
    (Tile.Construction.Passes.Delay.Guide.guidePiece μ p s).dropLast ++
      [Tile.Construction.Passes.Delay.GuideFork.lastGuideMove μ p s] =
      Tile.Construction.Passes.Delay.Guide.guidePiece μ p s := by
  have hlen : (Tile.Construction.Passes.Delay.Guide.guidePiece μ p s).length = 63 := by
    simp [Tile.Construction.Passes.Delay.Guide.guidePiece]
  have hi : 62 < (Tile.Construction.Passes.Delay.Guide.guidePiece μ p s).length := by omega
  have hd : (Tile.Construction.Passes.Delay.Guide.guidePiece μ p s).drop 62 =
      [Tile.Construction.Passes.Delay.GuideFork.lastGuideMove μ p s] := by
    rw [List.drop_eq_getElem_cons hi]
    have hp : Tile.Construction.Passes.Fan.StructuralGuide.thisPoint 62 = (30,1,0) := by decide
    simp [Tile.Construction.Passes.Delay.Guide.guidePiece,
        Tile.Construction.Passes.Delay.GuideFork.lastGuideMove, hp]
  have hs := List.take_append_drop 62 (Tile.Construction.Passes.Delay.Guide.guidePiece μ p s)
  rw [hd] at hs
  rw [← hs]
  simp

/-- The last station index reads the fork from its predecessor, so its input is `xm`.
Stated over a plain `Nat` index so the list decomposition stays well typed. -/
theorem station_input_last_nat (μ : Mode) (p : Parity) (s : DState) (b : Bool)
    (n : Nat) (hn : n < (stationList μ p s b).length)
    (hlast : n + 1 = (stationList μ p s b).length) :
    stationInput μ p s b ⟨n, hn⟩ = xm := by
  let pre := Tile.Construction.Passes.Delay.Station.nativeStationPiece μ p s b ++
    (Tile.Construction.Passes.Delay.Guide.guidePiece μ p (delta s b).2).dropLast
  have hs : stationList μ p s b = pre ++
      [Tile.Construction.Passes.Delay.GuideFork.lastGuideMove μ p (delta s b).2,
       Tile.Construction.Passes.Delay.GuideFork.forkMove μ p s b] := by
    change Tile.Construction.Passes.Delay.Station.nativeStationPiece μ p s b ++
      Tile.Construction.Passes.Delay.Guide.guidePiece μ p (delta s b).2 ++
      [Tile.Construction.Passes.Delay.GuideFork.forkMove μ p s b] = _
    rw [← guide_last_decomposition μ p (delta s b).2]
    simp only [pre, List.append_assoc, List.cons_append, List.nil_append]
  have hlen : (stationList μ p s b).length = pre.length + 2 := by
    rw [hs]
    simp
  have hi : n = pre.length + 1 := by omega
  have hz : n ≠ 0 := by omega
  have hc : (stationList μ p s b)[n]'hn =
      Tile.Construction.Passes.Delay.GuideFork.forkMove μ p s b := by
    have h : (stationList μ p s b)[n]? =
        some (Tile.Construction.Passes.Delay.GuideFork.forkMove μ p s b) := by
      rw [hs, hi]
      simp
    exact (List.getElem?_eq_some_iff.mp h).choose_spec
  have hp : (stationList μ p s b)[n - 1]'(by omega) =
      Tile.Construction.Passes.Delay.GuideFork.lastGuideMove μ p (delta s b).2 := by
    have h : (stationList μ p s b)[n - 1]? =
        some (Tile.Construction.Passes.Delay.GuideFork.lastGuideMove μ p (delta s b).2) := by
      rw [hs, hi]
      simp
    exact (List.getElem?_eq_some_iff.mp h).choose_spec
  apply station_input_of_geometry
  simp only [stationPrior, hz, dite_false, hc, hp]
  funext axis
  fin_cases axis <;> rfl

theorem station_input_last (μ : Mode) (p : Parity) (s : DState) (b : Bool)
    (i : Fin (stationList μ p s b).length)
    (hlast : i.val + 1 = (stationList μ p s b).length) :
    stationInput μ p s b i = xm :=
  station_input_last_nat μ p s b i.val i.isLt hlast

theorem station_last_move (μ : Mode) (p : Parity) (s : DState) (b : Bool)
    (i : Fin (stationList μ p s b).length)
    (hlast : i.val + 1 = (stationList μ p s b).length) :
    (stationList μ p s b)[i.val]'i.isLt =
      (pos 31 1 0, Tile.Construction.Passes.Delay.Station.forkTile μ p s b) := by
  have h := Tile.Construction.Arm.Parents.delay_station_last μ p s b
  rw [List.getLast?_eq_getElem?] at h
  have hj : (stationList μ p s b).length - 1 = i.val := by omega
  change (stationList μ p s b)[(stationList μ p s b).length - 1]? = some _ at h
  rw [hj, List.getElem?_eq_getElem i.isLt] at h
  exact Option.some.inj h

theorem station_last_of_pos (μ : Mode) (p : Parity) (s : DState) (b : Bool)
    (i : Fin (stationList μ p s b).length)
    (hp : ((stationList μ p s b)[i.val]'i.isLt).1 = pos 31 1 0) :
    i.val + 1 = (stationList μ p s b).length := by
  have hlen := station_length_ge_eight μ p s b
  let j : Fin (stationList μ p s b).length :=
    ⟨(stationList μ p s b).length - 1,by omega⟩
  have hj : j.val + 1 = (stationList μ p s b).length := by dsimp [j]; omega
  have he : i = j := station_position_injective μ p s b i j (by
    rw [station_last_move μ p s b j hj]
    exact hp)
  simpa only [he] using hj

theorem station_input_at_fork (μ : Mode) (p : Parity) (s : DState) (b : Bool)
    (i : Fin (stationList μ p s b).length)
    (hp : ((stationList μ p s b)[i.val]'i.isLt).1 = pos 31 1 0) :
    stationInput μ p s b i = xm :=
  station_input_last μ p s b i (station_last_of_pos μ p s b i hp)

namespace StationSupport

open Tile.Construction.Passes.Delay.Reader Tile.Construction.Passes.Delay.Store

open Tile.Construction.Passes.Delay.Return Tile.Construction.Passes.Delay.Station

open Tile.Construction.Passes.Delay.Guide Tile.Construction.Passes.Delay.PassRouteRun

open Tile.Construction.Passes.Delay.StoreRun

open Tile.Construction.Passes.Delay.DepositRepairStock (PortCover)

theorem cover_only (t : PhysicalTile 3 Label) (a b : Direction 3)
    (h : ∀ e, e ≠ a → e ≠ b → t e = none) : PortCover t := by
  refine ⟨a,b,?_⟩
  intro e he
  by_cases ha : e=a
  · exact Or.inl ha
  by_cases hb : e=b
  · exact Or.inr hb
  exact False.elim (he (h e ha hb))

theorem cover_if (a b : Direction 3) (g h : Label) :
    PortCover (fun e => if e=a then some g else if e=b then some h else none) := by
  apply cover_only _ a b
  intro e ha hb
  simp only [if_neg ha,if_neg hb]

theorem cover_tile2 (a : Direction 3) (g : Label)
    (b : Direction 3) (h : Label) : PortCover (tile2 a g b h) :=
  cover_if a b g h

theorem reader_cover (mu : Mode) (p : Parity) (s : DState) (b : Bool)
    (r : Tile.Construction.Passes.Delay.Reader.Role) (hr : r ≠ .en) :
    PortCover (readerTile mu p s b r) := by
  cases r <;> first
    | exact False.elim (hr rfl)
    | exact cover_if _ _ _ _

theorem guide_cover (mu : Mode) (p : Parity) (s : DState) (i : Fin 63) :
    PortCover (guideTile mu p s i) :=
  cover_if _ _ _ _

theorem start_cover (mu : Mode) (p : Parity) (s : DState) (b : Bool)
    (m : PhysicalMove 3 Label) (hm : m ∈ startMoves mu p s b) :
    PortCover m.2 := by
  cases p with
  | even =>
    simp [startMoves] at hm
    rcases hm with rfl | rfl | rfl
    all_goals exact cover_tile2 _ _ _ _
  | odd =>
    simp [startMoves] at hm
    rcases hm with rfl | rfl | rfl | rfl
    all_goals exact cover_tile2 _ _ _ _

theorem run_cover (mu : Mode) (p : Parity) (s : DState) (b : Bool)
    (i : Fin (northRunCount b (delta s b).1)) :
    PortCover (runMove mu p s b i).2 := by
  apply cover_only _ ym yp
  intro e hy hn
  simp [runMove,changedStoreTile,northRunTile,tile2,hy,hn]

theorem terminal_cover (mu : Mode) (p : Parity) (s : DState) (b : Bool)
    (m : PhysicalMove 3 Label) (hm : m ∈ terminalMoves mu p s b) :
    PortCover m.2 := by
  cases p with
  | even =>
    simp only [terminalMoves,show (Parity.even == Parity.odd)=false from rfl,
      Bool.false_eq_true,ite_false] at hm
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hm
    simp only [evenTerminal,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · apply cover_only _ ym xp
      intro e h1 h2
      cases hw : (delta s b).1 <;>
        simp [patchMove,changedStoreTile,storeX,sourceStoreY,hw,pos,tile2,h1,h2]
    · apply cover_only _ xm xp
      intro e h1 h2
      cases hw : (delta s b).1 <;>
        simp [patchMove,changedStoreTile,storeX,sourceStoreY,hw,pos,tile2,h1,h2]
    · apply cover_only _ xm zm
      intro e h1 h2
      cases hw : (delta s b).1 <;>
        simp [patchMove,changedStoreTile,storeX,sourceStoreY,hw,pos,tile2,h1,h2]
    · apply cover_only _ zp zm
      intro e h1 h2
      cases hw : (delta s b).1 <;>
        simp [patchMove,changedStoreTile,storeX,sourceStoreY,hw,pos,tile2,h1,h2]
    · apply cover_only _ zp xp
      intro e h1 h2
      cases hw : (delta s b).1 <;>
        simp [patchMove,changedStoreTile,storeX,sourceStoreY,hw,pos,tile2,h1,h2]
  | odd =>
    simp only [terminalMoves,show (Parity.odd == Parity.odd)=true from rfl,
      ite_true] at hm
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hm
    simp only [oddTerminal,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · apply cover_only _ ym zm
      intro e h1 h2
      cases hw : (delta s b).1 <;>
        simp [patchMove,changedStoreTile,storeX,sourceStoreY,hw,pos,tile2,h1,h2]
    · apply cover_only _ zp xp
      intro e h1 h2
      cases hw : (delta s b).1 <;>
        simp [patchMove,changedStoreTile,storeX,sourceStoreY,hw,pos,tile2,h1,h2]
    · apply cover_only _ xm xp
      intro e h1 h2
      cases hw : (delta s b).1 <;>
        simp [patchMove,changedStoreTile,storeX,sourceStoreY,hw,pos,tile2,h1,h2]
    · apply cover_only _ xm xp
      intro e h1 h2
      cases hw : (delta s b).1 <;>
        simp [patchMove,changedStoreTile,storeX,sourceStoreY,hw,pos,tile2,h1,h2]
    · apply cover_only _ xm zm
      intro e h1 h2
      cases hw : (delta s b).1 <;>
        simp [patchMove,changedStoreTile,storeX,sourceStoreY,hw,pos,tile2,h1,h2]
    · apply cover_only _ zp xp
      intro e h1 h2
      cases hw : (delta s b).1 <;>
        simp [patchMove,changedStoreTile,storeX,sourceStoreY,hw,pos,tile2,h1,h2]

theorem nativeStore_cover (mu : Mode) (p : Parity) (s : DState) (b : Bool)
    (m : PhysicalMove 3 Label) (hm : m ∈ nativeStorePiece mu p s b) :
    PortCover m.2 := by
  rw [nativeStore_decomposition] at hm
  simp only [List.mem_append,List.mem_cons] at hm
  rcases hm with (hs | hr) | hb | ht
  · exact start_cover mu p s b m hs
  · obtain ⟨i,_,rfl⟩ := List.mem_map.mp hr
    exact run_cover mu p s b i
  · subst m
    exact cover_tile2 _ _ _ _
  · exact terminal_cover mu p s b m ht

theorem changedReturn_cover (mu : Mode) (p : Parity) (s : DState) (b : Bool)
    (i : Fin (returnPoints p (delta s b).1).length) :
    PortCover (changedReturnTile mu p s b i) := by
  refine ⟨Tile.Construction.Passes.Fan.StructuralGuide.toward
      (returnPoint p (delta s b).1 i) (predecessor p (delta s b).1 i),
    Tile.Construction.Passes.Fan.StructuralGuide.toward
      (returnPoint p (delta s b).1 i) (successor p (delta s b).1 i),?_⟩
  intro e he
  by_cases hd : crossesDown p (delta s b).1 i = true ∧ e=ym
  · exact Or.inr (hd.2.trans
      (Tile.Construction.Passes.Delay.ReturnBridge.crossing_down_output_dir p (delta s b).1 i
          hd.1).symm)
  by_cases hi : crossesIn p (delta s b).1 i = true ∧ e=yp
  · exact Or.inl (hi.2.trans
      (Tile.Construction.Passes.Delay.ReturnBridge.crossing_in_input_dir p (delta s b).1 i
          hi.1).symm)
  by_cases hin : e = Tile.Construction.Passes.Fan.StructuralGuide.toward
      (returnPoint p (delta s b).1 i) (predecessor p (delta s b).1 i)
  · exact Or.inl hin
  by_cases hout : e = Tile.Construction.Passes.Fan.StructuralGuide.toward
      (returnPoint p (delta s b).1 i) (successor p (delta s b).1 i)
  · exact Or.inr hout
  exact False.elim (he (by
    simp only [changedReturnTile,if_neg hd,if_neg hi,returnTile,if_neg hin,if_neg hout]))

theorem nativeReturnPath_cover (mu : Mode) (p : Parity) (s : DState) (b : Bool)
    (m : PhysicalMove 3 Label) (hm : m ∈ nativeReturnPath mu p s b) :
    PortCover m.2 := by
  simp only [nativeReturnPath] at hm
  obtain ⟨i,_,hi⟩ := List.mem_flatMap.mp hm
  split_ifs at hi
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
    rcases hi with rfl | rfl
    · exact changedReturn_cover mu p s b i
    · exact cover_tile2 _ _ _ _
  · simp only [List.mem_singleton] at hi
    subst m
    exact changedReturn_cover mu p s b i

theorem changedLo_cover (mu : Mode) (p : Parity) (s : DState) (b : Bool)
    (m : PhysicalMove 3 Label)
    (hm : m ∈ (if p == .odd then oddLoTail mu p s b else evenLoTail mu p s b)) :
    PortCover (changedLoTile mu p s b m.1 m.2) := by
  cases p with
  | even =>
    simp only [show (Parity.even == Parity.odd)=false from rfl,
      Bool.false_eq_true,ite_false,evenLoTail,List.mem_cons,List.not_mem_nil,or_false] at hm
    rcases hm with rfl | rfl | rfl
    all_goals
      apply cover_only _ xm xp
      intro e h1 h2
      by_cases hz : e=zp <;>
        simp [changedLoTile,tile2,pos,h1,h2,hz,zp_ne_xm,zp_ne_xp]
  | odd =>
    simp only [show (Parity.odd == Parity.odd)=true from rfl,
      ite_true,oddLoTail,List.mem_singleton] at hm
    subst m
    apply cover_only _ xm xp
    intro e h1 h2
    by_cases hz : e=zp <;>
      simp [changedLoTile,tile2,pos,h1,h2,hz,zp_ne_xm,zp_ne_xp]

theorem nativeReturn_cover (mu : Mode) (p : Parity) (s : DState) (b : Bool)
    (m : PhysicalMove 3 Label) (hm : m ∈ nativeReturnPiece mu p s b) :
    PortCover m.2 := by
  simp only [nativeReturnPiece,List.mem_append] at hm
  rcases hm with hp | hl
  · exact nativeReturnPath_cover mu p s b m hp
  · obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hl
    exact changedLo_cover mu p s b x hx

theorem station_cover_or_forks (mu : Mode) (p : Parity) (s : DState) (b : Bool)
    (m : PhysicalMove 3 Label) (hm : m ∈ stationPiece mu p s b) :
    PortCover m.2 ∨
      (m.1 = readerPos b .en ∧ m.2 = readerTile mu p s b .en) ∨
      (m.1 = pos 31 1 0 ∧ m.2 = forkTile mu p s b) := by
  simp only [stationPiece,nativeStationPiece,List.mem_append,List.mem_singleton] at hm
  rcases hm with (((hr | hs) | ht) | hg) | hf
  · obtain ⟨r,_,rfl⟩ := List.mem_map.mp hr
    by_cases he : r = .en
    · subst r
      exact Or.inr (Or.inl ⟨rfl,rfl⟩)
    · exact Or.inl (reader_cover mu p s b r he)
  · exact Or.inl (nativeStore_cover mu p s b m hs)
  · exact Or.inl (nativeReturn_cover mu p s b m ht)
  · obtain ⟨i,_,rfl⟩ := List.mem_map.mp hg
    exact Or.inl (guide_cover mu p (delta s b).2 i)
  · have hf' := congrArg Prod.fst hf
    have hf'' := congrArg Prod.snd hf
    exact Or.inr (Or.inr ⟨hf',hf''⟩)

theorem cover_off_input (t : PhysicalTile 3 Label) (ht : PortCover t)
    (input output e : Direction 3) (hne : input ≠ output)
    (hin : t input ≠ none) (hout : t output ≠ none) (he : t e ≠ none)
    (notInput : e ≠ input) : e = output := by
  obtain ⟨a,b,h⟩ := ht
  rcases h input hin with hia | hib <;>
    rcases h output hout with hoa | hob <;>
    rcases h e he with hea | heb <;> simp_all

end StationSupport

namespace StationSupport

open Tile.Construction.Passes.Delay.Reader Tile.Construction.Passes.Delay.Station

theorem changed_lo_no_exit (mu : Mode) (p : Parity) (s : DState) (b : Bool)
    (x : PhysicalMove 3 Label)
    (member : x∈(if p==.odd then Tile.Construction.Passes.Delay.Return.oddLoTail mu p s b
      else Tile.Construction.Passes.Delay.Return.evenLoTail mu p s b)) :
    Tile.Construction.Passes.Delay.ExitReceivers.NoExitWire
      (Tile.Construction.Passes.Delay.Station.changedLoTile mu p s b x.1 x.2) := by
  cases p with
  | even =>
    simp only [show (Parity.even==Parity.odd)=false from rfl,Bool.false_eq_true,ite_false,
      Tile.Construction.Passes.Delay.Return.evenLoTail,List.mem_cons,List.not_mem_nil,
          or_false] at member
    rcases member with rfl | rfl | rfl
    all_goals
      intro e g exit face
      rcases e with ⟨axis,sign⟩
      fin_cases axis <;> cases sign <;>
        simp [Tile.Construction.Passes.Delay.Station.changedLoTile,
            Tile.Construction.Passes.Delay.Store.tile2,
          xm,xp,ym,yp,zm,zp,pos] at face
      all_goals subst g; simp [Tile.Construction.Passes.Delay.ExitReceivers.isExitWire] at exit
  | odd =>
    simp only [show (Parity.odd==Parity.odd)=true from rfl,ite_true,
      Tile.Construction.Passes.Delay.Return.oddLoTail,List.mem_singleton] at member
    subst x
    intro e g exit face
    rcases e with ⟨axis,sign⟩
    fin_cases axis <;> cases sign <;>
      simp [Tile.Construction.Passes.Delay.Station.changedLoTile,
          Tile.Construction.Passes.Delay.Store.tile2,
        xm,xp,ym,yp,zm,zp,pos] at face
    all_goals subst g; simp [Tile.Construction.Passes.Delay.ExitReceivers.isExitWire] at exit

theorem return_piece_no_exit (mu : Mode) (p : Parity) (s : DState) (b : Bool)
    (x : PhysicalMove 3 Label) (member : x∈Tile.Construction.Passes.Delay.Station.nativeReturnPiece
        mu p s b) :
    Tile.Construction.Passes.Delay.ExitReceivers.NoExitWire x.2 := by
  simp only [Tile.Construction.Passes.Delay.Station.nativeReturnPiece,List.mem_append] at member
  rcases member with path | tail
  · exact Tile.Construction.Passes.Delay.ExitReceivers.noExitWire_nativeReturnPath mu p s b x path
  · obtain ⟨m,hm,rfl⟩:=List.mem_map.mp tail
    exact changed_lo_no_exit mu p s b m hm

theorem reader_exit_face (mu : Mode) (p : Parity) (s : DState) (b : Bool)
    (role : Tile.Construction.Passes.Delay.Reader.Role) (e : Direction 3) (g : Label)
    (exit : Tile.Construction.Passes.Delay.ExitReceivers.isExitWire g=true)
    (face : Tile.Construction.Passes.Delay.Reader.readerTile mu p s b role e=some g) :
    role=.lu ∧ e=zm := by
  cases role <;> simp only [Tile.Construction.Passes.Delay.Reader.readerTile] at face
  all_goals
      split_ifs
          at face <;> cases
                          face <;> simp_all
                                      [Tile.Construction.Passes.Delay.ExitReceivers.isExitWire]

theorem guide_no_exit (mu : Mode) (p : Parity) (s : DState) (i : Fin 63) :
    Tile.Construction.Passes.Delay.ExitReceivers.NoExitWire
        (Tile.Construction.Passes.Delay.Guide.guideTile mu p s i) := by
  intro e g exit face
  simp only [Tile.Construction.Passes.Delay.Guide.guideTile] at face
  split_ifs at face <;> cases face <;> simp_all
                                          [Tile.Construction.Passes.Delay.ExitReceivers.isExitWire]

theorem station_prefix_exit (mu : Mode) (p : Parity) (s : DState) (b : Bool)
    (m : PhysicalMove 3 Label)
    (member : m∈Tile.Construction.Passes.Delay.Station.nativeStationPiece mu p s b++
      Tile.Construction.Passes.Delay.Guide.guidePiece mu p (delta s b).2)
    (e : Direction 3) (g : Label) (exit : Tile.Construction.Passes.Delay.ExitReceivers.isExitWire
        g=true)
    (face : m.2 e=some g) : m.1=pos (-1) 1 1 ∧ e=zm := by
  simp only [Tile.Construction.Passes.Delay.Station.nativeStationPiece,List.mem_append] at member
  rcases member with ((reader | store) | ret) | guide
  · obtain ⟨role,_,eq⟩:=List.mem_map.mp reader
    have tile : Tile.Construction.Passes.Delay.Reader.readerTile mu p s b role=m.2:=congrArg
        Prod.snd eq
    obtain ⟨rfl,he⟩:=reader_exit_face mu p s b role e g exit ((congrFun tile e).trans face)
    exact ⟨(congrArg Prod.fst eq).symm,he⟩
  · exact False.elim (Tile.Construction.Passes.Delay.ExitReceivers.noExitWire_nativeStorePiece mu p
      s b m store e g exit face)
  · exact False.elim (return_piece_no_exit mu p s b m ret e g exit face)
  · obtain ⟨i,_,eq⟩:=List.mem_map.mp guide
    have tile : Tile.Construction.Passes.Delay.Guide.guideTile mu p (delta s b).2 i=m.2:=congrArg
        Prod.snd eq
    exact False.elim (guide_no_exit mu p (delta s b).2 i e g exit ((congrFun tile e).trans face))

theorem station_project (μ : Mode) (p : Parity) (s : DState) (b : Bool)
    (m : PhysicalMove 3 Label) (member : m ∈ stationPiece μ p s b)
    (d : Direction 3) (g : Label) (face : m.2 d = some g)
    (notExit : Tile.Construction.Passes.Delay.ExitReceivers.isExitWire g ≠ true)
    (j : Fin 4) (u : PhysicalTile 3 String)
    (hu : u ∈ starInventory.stock)
    (receive : u ((Tile.Construction.Family.FrameAction.standard String).rotDir j d.opposite) =
      some (Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered g j)) :
    ∃ v ∈ Tile.Construction.Passes.Delay.Inventory.delayFamily.fibre d.opposite (some g),
      dlyRenderedTile j v = u := by
  have forbid :=
    Tile.Construction.Passes.Delay.StationExclusion.noForbidden_stationPiece μ p s b m member
  refine (Tile.Construction.Passes.Delay.StationRegistration.star_station_fibre g ?_ ?_
    j d.opposite u).mp (Tile.Construction.Family.Inventory.mem_fibre.mpr ⟨hu, receive⟩)
  · cases g with
    | north μ port => trivial
    | guide μ p state port => trivial
    | resetStart μ p key => exact False.elim (notExit rfl)
    | west w => exact False.elim (forbid d (.west w) face)
    | route μ p k port => exact False.elim (forbid d (.route μ p k port) face)
    | gate μ p => exact False.elim (forbid d (.gate μ p) face)
    | excursion μ p k port =>
        exact False.elim (forbid d (.excursion μ p k port) face)
  · intro ν q state equal
    apply notExit
    rw [equal]
    rfl

theorem step_output_nonempty {B : Finset (Position 3)}
    {a b : PhysicalMove 3 Label} {d : Direction 3}
    (step : LocalStepOK refDly (canonicalIndex refDly.tileSet) B ⟨a,d,b⟩) :
    a.2 d ≠ none := by
  have hm : b.2 ∈ incomingTiles refDly a.2 d := by
    rw [← indexedIncoming_eq_incomingTiles refDly
      (canonicalIndex refDly.tileSet) (canonicalIndex_checkB refDly.tileSet)]
    rw [step.2.2.1]
    exact Finset.mem_singleton_self _
  have hb := (mem_incomingTiles.mp hm).2
  change 0 < Tile.Construction.Passes.Delay.Stage.J.unitGlue.bond (b.2 d.opposite) (a.2 d) at hb
  obtain ⟨g, _, hg, _⟩ := (GluePhysics.bond_pos_iff _ _ _).mp hb
  rw [hg]
  exact Option.some_ne_none g

theorem reader_en_off_input (μ : Mode) (p : Parity) (s : DState) (b : Bool)
    (d : Direction 3) (g : Label) (hd : d ≠ xm)
    (face : readerTile μ p s b .en d = some g) :
    (d = ym ∧ g = .north μ (.branch p s false)) ∨
      (d = yp ∧ g = .north μ (.branch p s true)) := by
  simp only [readerTile] at face
  split_ifs at face <;> simp_all

end StationSupport

theorem branchStation_tile (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    Tile.Construction.Passes.Delay.Station.stationTile (branchStationIndex μ p s b) =
      Tile.Construction.Passes.Delay.Reader.readerTile μ p s b .branch := rfl

theorem branchStation_input (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    nativeInput (.inl (branchStationIndex μ p s b)) = if b then ym else yp := by
  change stationInput μ p s b (branchStationIndex μ p s b).2 = _
  apply station_input_of_geometry
  cases b <;> funext axis <;> fin_cases axis <;> rfl

theorem station_branch_receiver (μ : Mode) (p : Parity) (s : DState)
    (b : Bool) (j : Fin 4) (u : PhysicalTile 3 String)
    (hu : u ∈ Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock)
    (receive : u ((Tile.Construction.Family.FrameAction.standard String).rotDir j
        (if b then ym else yp)) =
      some (Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered
          (.north μ (.branch p s b)) j)) :
    ∃ a : NativeSrc, Tile.Construction.Passes.Delay.DepositFBoundary.dlyRenderedTile j
        (nativeTile a) = u ∧
      nativeInput a = if b then ym else yp := by
  have member : u ∈ Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.fibre
      ((Tile.Construction.Family.FrameAction.standard String).rotDir j (if b then ym else yp))
      (some (Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered
          (.north μ (.branch p s b)) j)) :=
    Tile.Construction.Family.Inventory.mem_fibre.mpr ⟨hu, receive⟩
  obtain ⟨v,hv,rendered⟩ :=
    (Tile.Construction.Passes.Delay.StationRegistration.star_station_fibre
      (.north μ (.branch p s b)) (by trivial)
      (by intro ν q state equal; cases equal)
      j (if b then ym else yp) u).mp member
  rw [Tile.Construction.Passes.Delay.ReaderReceivers.delayFamily_reader_branch_fibre μ p s b] at hv
  have veq := Finset.mem_singleton.mp hv
  refine ⟨.inl (branchStationIndex μ p s b), ?_, branchStation_input μ p s b⟩
  change Tile.Construction.Passes.Delay.DepositFBoundary.dlyRenderedTile j
    (Tile.Construction.Passes.Delay.Station.stationTile (branchStationIndex μ p s b)) = u
  rw [branchStation_tile, ← veq]
  exact rendered

theorem station_nonfinal_nonexit
    (μ : Mode) (p : Parity) (s : DState) (b : Bool)
    (i : Fin (stationList μ p s b).length)
    (hi : i.val + 1 < (stationList μ p s b).length)
    (d : Direction 3) (g : Label)
    (notInput : d ≠ stationInput μ p s b i)
    (face : ((stationList μ p s b)[i.val]'i.isLt).2 d = some g) :
    Tile.Construction.Passes.Delay.ExitReceivers.isExitWire g ≠ true := by
  intro exit
  let pre := Tile.Construction.Passes.Delay.Station.nativeStationPiece μ p s b ++
    Tile.Construction.Passes.Delay.Guide.guidePiece μ p (delta s b).2
  have length : (stationList μ p s b).length = pre.length + 1 := by
    simp only [stationList, Tile.Construction.Passes.Delay.Station.stationPiece, pre,
      List.length_append, List.length_singleton]
  have hi' : i.val + 1 < pre.length + 1 := by rw [← length]; exact hi
  have bound : i.val < pre.length := by omega
  have member : (stationList μ p s b)[i.val]'i.isLt ∈ pre := by
    have shape : stationList μ p s b =
        pre ++ [(pos 31 1 0, Tile.Construction.Passes.Delay.Station.forkTile μ p s b)] := rfl
    simpa only [shape, List.getElem_append_left bound] using
      (List.getElem_mem bound : pre[i.val]'bound ∈ pre)
  obtain ⟨first,back⟩ := StationSupport.station_prefix_exit
    μ p s b _ member d g exit face
  have input := station_input_at_lu μ p s b i first
  exact notInput (back.trans input.symm)

theorem station_two_port_contact
    (μ : Mode) (p : Parity) (s : DState) (b : Bool)
    (i : Nat) (hi : i + 1 < (stationList μ p s b).length)
    (cover : Tile.Construction.Passes.Delay.DepositRepairStock.PortCover
      ((stationList μ p s b)[i]'(Nat.lt_of_succ_lt hi)).2)
    (j : Fin 4) (d : Direction 3) (g : Label)
    (notInput : d ≠ stationInput μ p s b ⟨i,Nat.lt_of_succ_lt hi⟩)
    (notExit : Tile.Construction.Passes.Delay.ExitReceivers.isExitWire g ≠ true)
    (face : ((stationList μ p s b)[i]'(Nat.lt_of_succ_lt hi)).2 d = some g)
    (u : PhysicalTile 3 String)
    (hu : u ∈ Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock)
    (receive : u ((Tile.Construction.Family.FrameAction.standard String).rotDir j d.opposite) =
      some (Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered g j)) :
    ∃ a : NativeSrc, Tile.Construction.Passes.Delay.DepositFBoundary.dlyRenderedTile j
        (nativeTile a) = u ∧
      nativeInput a = d.opposite := by
  obtain ⟨out, step⟩ := station_step μ p s b i hi
  have distinct := station_forward_distinct μ p s b i hi out step
  have hin : ((stationList μ p s b)[i]'(Nat.lt_of_succ_lt hi)).2
      (stationInput μ p s b ⟨i,Nat.lt_of_succ_lt hi⟩) ≠ none := by
    intro he
    have h := station_hin μ p s b ⟨i,Nat.lt_of_succ_lt hi⟩
    rw [he] at h
    cases h
  have hout := StationSupport.step_output_nonempty step
  have hed := StationSupport.cover_off_input _
    cover _ out d distinct hin hout (by rw [face]; exact Option.some_ne_none g) notInput
  subst d
  have member : (stationList μ p s b)[i]'(by omega) ∈
      Tile.Construction.Passes.Delay.Station.stationPiece μ p s b :=
    List.getElem_mem (Nat.lt_of_succ_lt hi)
  obtain ⟨v,hv,rendered⟩ :=
    StationSupport.station_project μ p s b _ member
      out g face notExit j u hu receive
  have stock := (Tile.Construction.Family.Family.mem_fibre.mp hv).1
  have senderFramed :
      dlyRenderedTile j ((stationList μ p s b)[i]'(by omega)).2
        ((Tile.Construction.Family.FrameAction.standard String).rotDir j out) =
        some (Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered g j) := by
    rw [dlyRenderedTile_face]
    simp only [Equiv.symm_apply_apply, face, Option.map_some]
  have matching :
      dlyRenderedTile j v (((Tile.Construction.Family.FrameAction.standard String).rotDir j
          out).opposite) =
      dlyRenderedTile j ((stationList μ p s b)[i]'(by omega)).2
        ((Tile.Construction.Family.FrameAction.standard String).rotDir j out) := by
    rw [rendered, ← Tile.Construction.Passes.Delay.DepositRepairInternal.frame_opposite]
    exact receive.trans senderFramed.symm
  have incoming := StationSupport.native_incoming
    ((stationList μ p s b)[i]'(by omega)).2 v j out
    (native_mem (.inl ⟨(μ,p,s,b),⟨i,Nat.lt_of_succ_lt hi⟩⟩)) stock matching
    (by rw [senderFramed]; rfl)
  rw [← indexedIncoming_eq_incomingTiles refDly (canonicalIndex refDly.tileSet)
    (canonicalIndex_checkB refDly.tileSet), step.2.2.1] at incoming
  have exactNext := Finset.mem_singleton.mp incoming
  refine ⟨.inl ⟨(μ,p,s,b),⟨i+1,hi⟩⟩,?_,?_⟩
  · change Tile.Construction.Passes.Delay.DepositFBoundary.dlyRenderedTile j
      ((stationList μ p s b)[i+1]'hi).2 = u
    rw [← exactNext]
    exact rendered
  · exact station_input_of_step μ p s b i hi out _ step

theorem station_contact
    (μ : Mode) (p : Parity) (s : DState) (b : Bool)
    (i : Fin (stationList μ p s b).length)
    (j : Fin 4) (d : Direction 3) (g : Label)
    (face : ((stationList μ p s b)[i.val]'i.isLt).2 d = some g)
    (u : PhysicalTile 3 String)
    (hu : u ∈ Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock)
    (receive : u ((Tile.Construction.Family.FrameAction.standard String).rotDir j d.opposite) =
      some (Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered g j)) :
    d = stationInput μ p s b i ∨
      (∃ a : NativeSrc, Tile.Construction.Passes.Delay.DepositFBoundary.dlyRenderedTile j
          (nativeTile a) = u ∧
        nativeInput a = d.opposite) ∨
      (((stationList μ p s b)[i.val]'i.isLt).2 =
        Tile.Construction.Passes.Delay.Station.forkTile μ p s b ∧
        stationInput μ p s b i = xm) := by
  by_cases hd : d = stationInput μ p s b i
  · exact Or.inl hd
  by_cases hi : i.val + 1 < (stationList μ p s b).length
  · have member : (stationList μ p s b)[i.val]'i.isLt ∈
        Tile.Construction.Passes.Delay.Station.stationPiece μ p s b := List.getElem_mem i.isLt
    rcases StationSupport.station_cover_or_forks
      μ p s b _ member with cover | en | fork
    · have notExit := station_nonfinal_nonexit μ p s b i hi d g hd face
      exact Or.inr (Or.inl
        (station_two_port_contact μ p s b i.val hi cover j d g
          hd notExit face u hu receive))
    · have input := station_input_at_en μ p s b i en.1
      have notXm : d ≠ xm := fun h => hd (h.trans input.symm)
      rw [en.2] at face
      rcases StationSupport.reader_en_off_input
        μ p s b d g notXm face with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact Or.inr (Or.inl
          (station_branch_receiver μ p s false j u hu receive))
      · exact Or.inr (Or.inl
          (station_branch_receiver μ p s true j u hu receive))
    · exact Or.inr (Or.inr
        ⟨fork.2,station_input_at_fork μ p s b i fork.1⟩)
  · have last : i.val + 1 = (stationList μ p s b).length := by
      have := i.isLt
      omega
    exact Or.inr (Or.inr
      ⟨congrArg Prod.snd (station_last_move μ p s b i last),
       station_input_last μ p s b i last⟩)

theorem rot_zp (j : Fin 4) : rot j zp = zp := by fin_cases j <;> rfl

theorem rot_zp_opp (j : Fin 4) : (rot j zp).opposite = zm := by
  rw [rot_zp]; rfl

theorem rot_yp_opp (j : Fin 4) : (rot j yp).opposite = rot j ym := by
  rw [← Tile.Construction.Passes.Delay.DepositRepairInternal.frame_opposite j yp, yp_opp]

theorem retained_receiver (g : Label) (hg : Retained g)
    (j : Fin 4) (d : Direction 3) (u : PhysicalTile 3 String)
    (t : PhysicalTile 3 Label)
    (hu : u ∈ starInventory.stock)
    (hf : u (rot j d) =
      some (Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered g j))
    (ht : Tile.Construction.Passes.Delay.Inventory.delayFamily.fibre d (some g) = {t}) :
    dlyRenderedTile j t = u := by
  obtain ⟨w, hw, he⟩ :=
    (Tile.Construction.Passes.Delay.TailRegistration.star_retained_fibre g
      (by change Retained g; exact hg) j d u).mp
      (Tile.Construction.Family.Inventory.mem_fibre.mpr ⟨hu,hf⟩)
  rw [ht] at hw
  obtain rfl := Finset.mem_singleton.mp hw
  exact he

theorem route_receiver (μ : Mode) (p : Parity)
    (s : LiveState) (r : Role (keyOf s.val))
    (j : Fin 4) (u : PhysicalTile 3 String) (d : Direction 3)
    (ht : dlyRenderedTile j (roleTile μ p (keyOf s.val) r) = u)
    (hi : routeInput (keyOf s.val) r = d.opposite) :
    NativeReceiver j u d :=
  ⟨.inr ⟨(μ,p,s),r⟩,ht,hi⟩

theorem lu_receiver (μ : Mode) (p : Parity) (s : DState)
    (j : Fin 4) (u : PhysicalTile 3 String)
    (hu : u ∈ starInventory.stock)
    (hf : u (rot j zp.opposite) =
      some (Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered
          (.north μ (.lo p s 3)) j)) :
    NativeReceiver j u zp := by
  have hz : rot j zm = zm := by fin_cases j <;> rfl
  have hm : u ∈ starInventory.fibre zm
      (some (Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered
          (.north μ (.lo p s 3)) j)) :=
    Tile.Construction.Family.Inventory.mem_fibre.mpr ⟨hu,by simpa only
                                                                [show zp.opposite = zm from rfl,hz]
                                                                using hf⟩
  rw [Tile.Construction.Passes.Delay.TailRegistration.star_lo3_fibre] at hm
  refine ⟨.inl (lu_index μ p s),?_,?_⟩
  · exact (Finset.mem_singleton.mp hm).symm
  · exact lu_index_input μ p s

theorem lowerRole_tile (μ : Mode) (p : Parity) (k : DKey)
    (h : Tile.Construction.Passes.Delay.West.continuing k = true) (first : Bool)
    (i : Fin (lowerPoints 31 0 first).length) :
    roleTile μ p k (lowerRole k h first i) =
      lowerTile μ p k first 31 0 i := by
  cases first <;> rfl

theorem lowerRole_input (k : DKey)
    (h : Tile.Construction.Passes.Delay.West.continuing k = true) (first : Bool)
    (i : Fin (lowerPoints 31 0 first).length) :
    routeInput k (lowerRole k h first i) = lowerIncoming first i := by
  cases first <;> rfl

theorem lower_contact (μ : Mode) (p : Parity) (s : LiveState)
    (hs : Tile.Construction.Passes.Delay.West.continuing (keyOf s.val) = true)
    (first : Bool) (i : Fin (lowerPoints 31 0 first).length)
    (j : Fin 4) (u : PhysicalTile 3 String) (d : Direction 3) (g : Label)
    (hu : u ∈ starInventory.stock)
    (hf : lowerTile μ p (keyOf s.val) first 31 0 i d = some g)
    (hr : u (rot j d.opposite) =
      some (Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered g j)) :
    d = lowerIncoming first i ∨ NativeReceiver j u d := by
  rcases Tile.Construction.Passes.Delay.SerialClassifier.serialTile_face_cases _ _ _ _ _ i d g hf
      with
    hin | ⟨more,hout,hg⟩ | ⟨last,hfinal⟩
  · exact Or.inl hin.1
  · have hd : d = lowerOutgoing first i := by
      simpa only [lowerOutgoing,more,↓reduceDIte] using hout
    rw [hd] at hr ⊢
    subst g
    have ht := retained_receiver (.route μ p (keyOf s.val) (.lowerEdge first i.val))
      trivial j (lowerOutgoing first i).opposite u
      (lowerTile μ p (keyOf s.val) first 31 0 ⟨i.val+1,more⟩)
      hu hr (Tile.Construction.Passes.Delay.SegmentReceivers.delayFamily_lowerEdge_fibre
        μ p s.val hs first i more)
    apply Or.inr
    apply route_receiver μ p s (lowerRole (keyOf s.val) hs first ⟨i.val+1,more⟩)
    · simpa only [lowerRole_tile] using ht
    · rw [lowerRole_input]
      exact (lower_internal_geometry first i more).2
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj hfinal)
    have ht := retained_receiver
      (.west ⟨μ,p,keyOf s.val,.entrance⟩) trivial j xp u
      (westTile μ p (keyOf s.val) 0) hu hr
      (Tile.Construction.Passes.Delay.StructuralWestJoint.delayFamily_west_fibre μ p s.val 0 hs)
    exact Or.inr (route_receiver μ p s (.west hs 0) j u xm ht rfl)

theorem head_contact (μ : Mode) (p : Parity) (s : LiveState)
    (hs : Tile.Construction.Passes.Delay.West.continuing (keyOf s.val) = true)
    (i : Fin (headPoints (-1) 0).length)
    (j : Fin 4) (u : PhysicalTile 3 String) (d : Direction 3) (g : Label)
    (hu : u ∈ starInventory.stock)
    (hf : headTile μ p (keyOf s.val) (nextLaunch μ p (keyOf s.val)) (-1) 0 i d = some g)
    (hr : u (rot j d.opposite) =
      some (Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered g j)) :
    d = headIncoming i ∨ NativeReceiver j u d := by
  rcases Tile.Construction.Passes.Delay.SerialClassifier.serialTile_face_cases _ _ _ _ _ i d g hf
      with
    hin | ⟨more,hout,hg⟩ | ⟨last,hfinal⟩
  · exact Or.inl hin.1
  · have hd : d = headOutgoing i := by
      simpa only [headOutgoing,more,↓reduceDIte] using hout
    rw [hd] at hr ⊢
    subst g
    have ht := retained_receiver (.route μ p (keyOf s.val) (.headEdge i.val))
      trivial j (headOutgoing i).opposite u
      (headTile μ p (keyOf s.val) (nextLaunch μ p (keyOf s.val)) (-1) 0
        ⟨i.val+1,more⟩) hu hr
      (Tile.Construction.Passes.Delay.HeadReceivers.delayFamily_headEdge_fibre μ p s.val hs i more)
    exact Or.inr (route_receiver μ p s (.head hs ⟨i.val+1,more⟩) j u
      (headOutgoing i) ht (head_internal_geometry i more).2)
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj hfinal)
    exact Or.inr (lu_receiver μ p.flip (nextState (keyOf s.val)) j u hu hr)

theorem tailFork_faces (μ : Mode) (p : Parity) (k : DKey) (e : Direction 3) :
    tailForkTile μ p k e ≠ none ↔ e = xp ∨ e = zm ∨ e = zp := by
  constructor
  · intro h
    by_contra hc
    simp only [not_or] at hc
    exact h (by simp only [tailForkTile, if_neg hc.1, if_neg hc.2.1, if_neg hc.2.2])
  · rintro (rfl | rfl | rfl) <;> simp [tailForkTile, zm_ne_xp, zp_ne_xp, zp_ne_zm]

theorem middleFork_faces (μ : Mode) (p : Parity) (k : DKey) (e : Direction 3) :
    middleForkTile μ p k e ≠ none ↔ e = xp ∨ e = zm ∨ e = zp := by
  constructor
  · intro h
    by_contra hc
    simp only [not_or] at hc
    exact h (by simp only [middleForkTile, if_neg hc.1, if_neg hc.2.1, if_neg hc.2.2])
  · rintro (rfl | rfl | rfl) <;> simp [middleForkTile, zm_ne_xp, zp_ne_xp, zp_ne_zm]

theorem fork_route_contact (μ : Mode) (p : Parity) (s : LiveState)
    (hs : Tile.Construction.Passes.Delay.West.continuing (keyOf s.val) = true)
    (first : Bool) (j : Fin 4) (u : PhysicalTile 3 String)
    (d : Direction 3) (g : Label)
    (hu : u ∈ starInventory.stock)
    (hf : (if first then tailForkTile μ p (keyOf s.val)
      else middleForkTile μ p (keyOf s.val)) d = some g)
    (hr : u (rot j d.opposite) =
      some (Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered g j)) :
    d = xp ∨ NativeReceiver j u d := by
  by_cases hi : d = xp
  · exact Or.inl hi
  by_cases hz : d = zm
  · subst d
    have hg : g = .route μ p (keyOf s.val) (.lowerStart first) := by
      cases first <;> simpa [tailForkTile,middleForkTile,xp,xm,yp,ym,zp,zm] using hf.symm
    subst g
    have ht := retained_receiver (.route μ p (keyOf s.val) (.lowerStart first))
      trivial j zp u
      (lowerTile μ p (keyOf s.val) first 31 0
                                          (Tile.Construction.Passes.Delay.SegmentStarts.lowerZero
          first))
      hu hr (Tile.Construction.Passes.Delay.SegmentStarts.delayFamily_lowerStart_fibre μ p s.val hs
          first)
    apply Or.inr
    apply route_receiver μ p s
      (lowerRole (keyOf s.val) hs first (Tile.Construction.Passes.Delay.SegmentStarts.lowerZero
                                          first))
    · simpa only [lowerRole_tile] using ht
    · rw [lowerRole_input]
      cases first <;> rfl
  · have hz' : d = zp := by
      have hne' : (if first then tailForkTile μ p (keyOf s.val)
          else middleForkTile μ p (keyOf s.val)) d ≠ none := by
        rw [hf]; exact Option.some_ne_none g
      have hdom : d = xp ∨ d = zm ∨ d = zp := by
        cases first
        · exact (middleFork_faces μ p (keyOf s.val) d).mp hne'
        · exact (tailFork_faces μ p (keyOf s.val) d).mp hne'
      rcases hdom with h | h | h
      · exact absurd h hi
      · exact absurd h hz
      · exact h
    subst d
    have hg : g = .route μ p (keyOf s.val) .upperStart := by
      cases first <;> simpa [tailForkTile,middleForkTile,xp,xm,yp,ym,zp,zm] using hf.symm
    subst g
    have ht := retained_receiver (.route μ p (keyOf s.val) .upperStart)
      trivial j zm u
      (headTile μ p (keyOf s.val) (nextLaunch μ p (keyOf s.val)) (-1) 0
        Tile.Construction.Passes.Delay.SegmentStarts.headZero) hu hr
      (Tile.Construction.Passes.Delay.SegmentStarts.delayFamily_upperStart_fibre μ p s.val hs)
    exact Or.inr
        (route_receiver μ p s (.head hs Tile.Construction.Passes.Delay.SegmentStarts.headZero)
      j u zp ht (by rfl))

theorem west_contact (μ : Mode) (p : Parity) (s : LiveState)
    (hs : Tile.Construction.Passes.Delay.West.continuing (keyOf s.val) = true) (i : Fin 30)
    (j : Fin 4) (u : PhysicalTile 3 String) (d : Direction 3) (g : Label)
    (hu : u ∈ starInventory.stock)
    (hf : westTile μ p (keyOf s.val) i d = some g)
    (hr : u (rot j d.opposite) =
      some (Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered g j)) :
    d = xp ∨ NativeReceiver j u d := by
  by_cases hi : d = xp
  · exact Or.inl hi
  have hd : d = xm := by
    by_contra hne
    simp [westTile,Tile.Construction.Passes.Delay.West.westTile,hi,hne] at hf
  subst d
  have hg : g = .west (Tile.Construction.Passes.Delay.West.label μ p (keyOf s.val)
      (Tile.Construction.Passes.Delay.West.outgoing i)) := by
    simpa [westTile,Tile.Construction.Passes.Delay.West.westTile,xp,xm] using hf.symm
  subst g
  by_cases more : i.val+1 < 30
  · have hw : Tile.Construction.Passes.Delay.West.outgoing i =
        Tile.Construction.Passes.Delay.West.incoming ⟨i.val+1,more⟩ := by
      simp [Tile.Construction.Passes.Delay.West.outgoing,
          Tile.Construction.Passes.Delay.West.incoming,more]
    rw [hw] at hr
    have ht := retained_receiver (.west (Tile.Construction.Passes.Delay.West.label μ p (keyOf s.val)
      (Tile.Construction.Passes.Delay.West.incoming ⟨i.val+1,more⟩))) trivial j xp u
      (westTile μ p (keyOf s.val) ⟨i.val+1,more⟩) hu hr
      (Tile.Construction.Passes.Delay.StructuralWestJoint.delayFamily_west_fibre μ p s.val
          ⟨i.val+1,more⟩ hs)
    exact Or.inr (route_receiver μ p s (.west hs ⟨i.val+1,more⟩) j u xm ht rfl)
  · have hw : Tile.Construction.Passes.Delay.West.outgoing i = .arrive := by
      simp only [Tile.Construction.Passes.Delay.West.outgoing,more,↓reduceDIte]
    rw [hw] at hr
    have ht := retained_receiver (.west (Tile.Construction.Passes.Delay.West.label μ p
        (keyOf s.val) .arrive))
      trivial j xp u (middleForkTile μ p (keyOf s.val)) hu hr
      (Tile.Construction.Passes.Delay.SegmentReceivers.delayFamily_west_arrive_fibre μ p s.val hs)
    exact Or.inr (route_receiver μ p s (.middleFork hs) j u xm ht rfl)

theorem deposit_prefix_not_star (μ : Mode) (p : Parity) (s : DState)
    (dep : ∃ phase bit first final, keyOf s = .deposit phase bit first final)
    (j : Fin 4) (i : Fin (prefixPoints 31 0 (keyOf s)).length) :
    dlyRenderedTile j (prefixTile μ p (keyOf s) 31 0 i) ∉ starInventory.stock := by
  let a : Tile.Construction.Passes.Delay.DepositRepairStock.Params := (μ,p,⟨s,dep⟩)
  apply Tile.Construction.Passes.Delay.DepositRepairStock.deleted_not_mem_star
  apply (Tile.Construction.Passes.Delay.DepositRepairStock.mem_E_iff _).mpr
  exact ⟨a,j,i,rfl⟩

theorem prefix_contact (μ : Mode) (p : Parity) (s : LiveState)
    (i : Fin (prefixPoints 31 0 (keyOf s.val)).length)
    (j : Fin 4) (u : PhysicalTile 3 String) (d : Direction 3) (g : Label)
    (hself : dlyRenderedTile j (prefixTile μ p (keyOf s.val) 31 0 i) ∈ starInventory.stock)
    (hu : u ∈ starInventory.stock)
    (hf : prefixTile μ p (keyOf s.val) 31 0 i d = some g)
    (hr : u (rot j d.opposite) =
      some (Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered g j)) :
    d = prefixIncoming (keyOf s.val) i ∨ NativeReceiver j u d := by
  have hidle : ∃ phase, keyOf s.val = .idle phase := by
    cases hk : keyOf s.val with
    | idle phase => exact ⟨phase, rfl⟩
    | deposit phase bit first final =>
        exact False.elim (deposit_prefix_not_star μ p s.val
          ⟨phase,bit,first,final,hk⟩ j i hself)
    | dormant =>
        have h := s.property
        rw [hk] at h
        cases h
  obtain ⟨phase,hkey⟩ := hidle
  rcases Tile.Construction.Passes.Delay.SerialClassifier.serialTile_face_cases _ _ _ _ _ i d g hf
      with
    hin | ⟨more,hout,hg⟩ | ⟨last,hfinal⟩
  · exact Or.inl hin.1
  · have hd : d = prefixOutgoing (keyOf s.val) i := by
      simpa only [prefixOutgoing,more,↓reduceDIte] using hout
    rw [hd] at hr ⊢
    subst g
    have hmem : u ∈ starInventory.fibre (rot j (prefixOutgoing (keyOf s.val) i).opposite)
        (some (Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered
          (.route μ p (.idle phase) (.tailEdge i.val)) j)) :=
      Tile.Construction.Family.Inventory.mem_fibre.mpr ⟨hu,by simpa only [prefixEdge,hkey] using hr⟩
    obtain ⟨w,hw,he⟩ :=
      (Tile.Construction.Passes.Delay.IdleRegistration.star_idle_edge_fibre
        μ p phase i.val j (prefixOutgoing (keyOf s.val) i).opposite u).mp hmem
    have hw' : w ∈ Tile.Construction.Passes.Delay.Inventory.delayFamily.fibre
        (prefixOutgoing (keyOf s.val) i).opposite
        (some (prefixEdge μ p (keyOf s.val) i.val)) := by
      simpa only [prefixEdge,hkey] using hw
    rw [Tile.Construction.Passes.Delay.PrefixReceivers.delayFamily_prefixEdge_fibre μ p s.val
      s.property i more (Tile.Construction.Passes.Delay.PrefixIndexed.internal_geometry s.val i
          more).2] at hw'
    obtain rfl := Finset.mem_singleton.mp hw'
    exact Or.inr (route_receiver μ p s (.prefix ⟨i.val+1,more⟩) j u
      (prefixOutgoing (keyOf s.val) i) he
      (Tile.Construction.Passes.Delay.PrefixIndexed.internal_geometry s.val i more).2)
  · have hfin : prefixFinal μ p (keyOf s.val) =
        some (xm,.route μ p (keyOf s.val) .tailFork) := by
      rw [hkey]
      rfl
    rw [hfin] at hfinal
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj hfinal)
    have hs : Tile.Construction.Passes.Delay.West.continuing (keyOf s.val) = true := by
      rw [hkey]
      rfl
    have hm : u ∈ starInventory.fibre (rot j xp)
        (some (Tile.Construction.Passes.Delay.DepositProbeTailBoundary.framedQuery
            (.tail μ p (keyOf s.val)) j)) :=
      Tile.Construction.Family.Inventory.mem_fibre.mpr ⟨hu,by
        simpa only [xm_opp, Tile.Construction.Passes.Delay.DepositBoundaryEncoding.boundary_tail,
          Tile.Construction.Passes.Delay.DepositProbeTailBoundary.framedQuery,
              Tile.Construction.Passes.Delay.DepositProbeTailBoundary.querySpell] using hr⟩
    rw [Tile.Construction.Passes.Delay.DepositRepairFibres.continuing_tail_fibre j μ p s.val hs]
        at hm
    exact Or.inr (route_receiver μ p s (.tailFork hs) j u xm
      (Finset.mem_singleton.mp hm).symm rfl)

theorem route_contact (μ : Mode) (p : Parity) (s : LiveState)
    (r : Role (keyOf s.val)) (j : Fin 4) (u : PhysicalTile 3 String)
    (d : Direction 3) (g : Label)
    (hself : dlyRenderedTile j (roleTile μ p (keyOf s.val) r) ∈ starInventory.stock)
    (hu : u ∈ starInventory.stock)
    (hf : roleTile μ p (keyOf s.val) r d = some g)
    (hr : u (rot j d.opposite) =
      some (Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered g j)) :
    d = routeInput (keyOf s.val) r ∨ NativeReceiver j u d := by
  cases r with
  | «prefix» i => exact prefix_contact μ p s i j u d g hself hu hf hr
  | tailFork hs => exact fork_route_contact μ p s hs true j u d g hu hf hr
  | lowerFirst hs i => exact lower_contact μ p s hs true i j u d g hu hf hr
  | lowerMiddle hs i => exact lower_contact μ p s hs false i j u d g hu hf hr
  | west hs i => exact west_contact μ p s hs i j u d g hu hf hr
  | middleFork hs => exact fork_route_contact μ p s hs false j u d g hu hf hr
  | head hs i => exact head_contact μ p s hs i j u d g hu hf hr

theorem idle_reset_native_child (μ : Mode) (p : Parity) (q : DState)
    (phase : Nat) (hq : keyOf q = .idle phase) :
    ∃ a : NativeSrc,
      nativeTile a = Tile.Construction.Passes.Delay.Driver.headTile μ p q ∧
      nativeInput a = ym := by
  have hlive : (keyOf q).live = true := by rw [hq]; rfl
  let i := Tile.Construction.Passes.Delay.StructuralRouteEntry.firstIndex 31 0 (keyOf q) hlive
  refine ⟨.inr ⟨(μ,p,⟨q,hlive⟩), .prefix i⟩, ?_, ?_⟩
  · exact (Tile.Construction.Passes.Delay.ExitReceivers.headTile_eq_first μ p q hlive).symm
  · change Tile.Construction.Passes.Fan.StructuralGuide.toward
      (Tile.Construction.Passes.Delay.StructuralRoutePrefix.point (prefixPoints 31 0 (keyOf q)) i)
      (31,1,0) = ym
    have hp : Tile.Construction.Passes.Delay.StructuralRoutePrefix.point
        (prefixPoints 31 0 (keyOf q)) i = (31,2,0) :=
      Tile.Construction.Passes.Delay.StructuralRouteEntry.getElem_zero_of_head _ _
        (Tile.Construction.Passes.Delay.StructuralRouteEntry.prefixPoints_head 31 0 (keyOf q) hlive)
        (Tile.Construction.Passes.Delay.StructuralRouteEntry.prefixPoints_pos 31 0 (keyOf q) hlive)
    rw [hp]
    rfl

namespace DecisionFork

open Tile.Construction.Passes.Delay.DepositRepairStock

open Tile.Construction.Passes.Delay.DepositRepairInternal

open Tile.Construction.Passes.Delay.DepositFBoundary

theorem rot_zp (j : Fin 4) : rot j zp = zp := by
  fin_cases j <;> rfl

theorem lo3_receiver (mu : Mode) (p : Parity) (q : DState) (j : Fin 4)
    (u : PhysicalTile 3 String) (hu : u ∈ starInventory.stock)
    (hf : u zm = some
      (Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered (.north mu (.lo p q 3))
          j)) :
    u = dlyRenderedTile j (Tile.Construction.Passes.Delay.Driver.luTile mu p q) := by
  have hm : u ∈ starInventory.fibre zm
      (some (Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered
          (.north mu (.lo p q 3)) j)) :=
    Tile.Construction.Family.Inventory.mem_fibre.mpr ⟨hu, hf⟩
  rw [Tile.Construction.Passes.Delay.TailRegistration.star_lo3_fibre] at hm
  exact Finset.mem_singleton.mp hm

theorem fork_positive_contact (mu : Mode) (p : Parity) (s : DState) (b : Bool)
    (j : Fin 4) (u : PhysicalTile 3 String) (e : Direction 3)
    (hu : u ∈ starInventory.stock)
    (hpos : 0 < bondStrength Tile.Construction.Platform.TileNumbering.glue.interactionLaw
      (dlyRenderedTile j (Tile.Construction.Passes.Delay.Station.forkTile mu p s b)) u e) :
    ForkCase mu p (delta s b).2 j u e := by
  obtain ⟨d, rfl⟩ := (rot j).surjective e
  obtain ⟨L, hX, hY⟩ := Tile.Construction.Orientation.Projection.positive_faces _ _ _ hpos
  rw [dlyRenderedTile_face] at hX
  simp only [Equiv.symm_apply_apply] at hX
  obtain ⟨g, hg, hgL⟩ := Option.map_eq_some_iff.mp hX
  rw [← hgL] at hY
  by_cases hi : d = xm
  · exact Or.inl (congrArg (rot j) hi)
  by_cases hz : d = zp
  · subst d
    have hlabel : g = .north mu (.lo p (delta s b).2 3) := by
      simpa [Tile.Construction.Passes.Delay.Station.forkTile,xp,xm,yp,ym,zp,zm] using hg.symm
    subst g
    have hrecv : u zm = some
        (Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered
          (.north mu (.lo p (delta s b).2 3)) j) := by
      simpa only [rot_zp_opp] using hY
    exact Or.inr (Or.inl
      ⟨lo3_receiver mu p (delta s b).2 j u hu hrecv, by rw [rot_zp]; rfl⟩)
  have hy : d = yp := by
    by_contra hne
    simp only [Tile.Construction.Passes.Delay.Station.forkTile, if_neg hi, if_neg hz,
      if_neg hne] at hg
    cases hg
  subst d
  have hlabel : g = .resetStart mu p (resetToken (delta s b).2) := by
    simpa [Tile.Construction.Passes.Delay.Station.forkTile,xp,xm,yp,ym,zp,zm] using hg.symm
  subst g
  have hrecv : u (rot j ym) =
      some (Tile.Construction.Passes.Delay.DepositProbeTailBoundary.framedQuery
        (.reset mu p (resetToken (delta s b).2)) j) := by
    simpa only [rot_yp_opp, Tile.Construction.Passes.Delay.DepositBoundaryEncoding.boundary_reset,
      Tile.Construction.Passes.Delay.DepositProbeTailBoundary.framedQuery,
          Tile.Construction.Passes.Delay.DepositProbeTailBoundary.querySpell] using hY
  have hdir : (rot j yp).opposite = rot j ym :=
    (frame_opposite j yp).symm
  cases hkey : keyOf (delta s b).2 with
  | dormant =>
      have hf : u (rot j ym) =
          some (Tile.Construction.Passes.Delay.DepositProbeTailBoundary.framedQuery
            (.reset mu p (.dormant (delta s b).2)) j) := by
        simpa only [resetToken, hkey] using hrecv
      have hm : u ∈ starInventory.fibre (rot j ym)
          (some (Tile.Construction.Passes.Delay.DepositProbeTailBoundary.framedQuery
            (.reset mu p (.dormant (delta s b).2)) j)) :=
        Tile.Construction.Family.Inventory.mem_fibre.mpr ⟨hu, hf⟩
      rw [Tile.Construction.Passes.Delay.DepositRepairFibres.dormant_reset_empty] at hm
      exact False.elim (Finset.notMem_empty u hm)
  | idle phase =>
      have hf : u (rot j ym) =
          some (Tile.Construction.Passes.Delay.DepositProbeTailBoundary.framedQuery
            (.reset mu p (.live (keyOf (delta s b).2))) j) := by
        simpa only [resetToken, hkey] using hrecv
      have hm : u ∈ starInventory.fibre (rot j ym)
          (some (Tile.Construction.Passes.Delay.DepositProbeTailBoundary.framedQuery
            (.reset mu p (.live (keyOf (delta s b).2))) j)) :=
        Tile.Construction.Family.Inventory.mem_fibre.mpr ⟨hu, hf⟩
      rw [Tile.Construction.Passes.Delay.DepositRepairFibres.idle_reset_fibre j mu p (delta s b).2
          phase hkey] at hm
      exact Or.inr (Or.inr (Or.inl ⟨phase, hkey, Finset.mem_singleton.mp hm, hdir⟩))
  | deposit phase bit first final =>
      let a : Tile.Construction.Passes.Delay.DepositRepairStock.Params :=
        (mu, p, ⟨(delta s b).2, ⟨phase, bit, first, final, hkey⟩⟩)
      have hf : u (rot j ym) =
          some (Tile.Construction.Passes.Delay.DepositProbeTailBoundary.framedQuery
            (.reset a.1 a.2.1 (.live (Tile.Construction.Passes.Delay.DepositRepairStock.key a)))
                j) := by
        simpa only [a, Tile.Construction.Passes.Delay.DepositRepairStock.key, resetToken, hkey]
            using hrecv
      have hm : u ∈ starInventory.fibre (rot j ym)
          (some (Tile.Construction.Passes.Delay.DepositProbeTailBoundary.framedQuery
            (.reset a.1 a.2.1 (.live (Tile.Construction.Passes.Delay.DepositRepairStock.key a)))
                j)) :=
        Tile.Construction.Family.Inventory.mem_fibre.mpr ⟨hu, hf⟩
      rw [Tile.Construction.Passes.Delay.DepositRepairFibres.deposit_reset_fibre a j] at hm
      exact Or.inr (Or.inr (Or.inr
        ⟨a, rfl, rfl, rfl, Finset.mem_singleton.mp hm, hdir⟩))

end DecisionFork

namespace Travel

open Tile.Construction.Passes.Delay.DepositTravelBoundary

open Tile.Construction.Travel.TrvStationOrient (strTile)

open Tile.Construction.Passes.Lift.Lift1J (Ent readerTileL)

open Tile.Construction.Travel.J (entsT)

open Tile.Construction.Travel.TrvControl (written)

end Travel

theorem source_child (j : Fin 4) (a : NativeSrc)
    (u : PhysicalTile 3 String) (e : Direction 3)
    (hu : u ∈ starInventory.stock)
    (ht : dlyRenderedTile j (nativeTile a) = u)
    (hi : e.opposite = rot j (nativeInput a)) :
    ∃ s' : Src, tileRaw s' = u ∧ e.opposite = input s' := by
  exact ⟨.native j ⟨a, by simpa only [InStar, ht] using hu⟩, ht, hi⟩

theorem native_receiver_child (j : Fin 4)
    (u : PhysicalTile 3 String) (d : Direction 3)
    (hu : u ∈ starInventory.stock) (h : NativeReceiver j u d) :
    ∃ s' : Src, tileRaw s' = u ∧ (rot j d).opposite = input s' := by
  obtain ⟨a,ht,hi⟩ := h
  apply source_child j a u (rot j d) hu ht
  exact (Tile.Construction.Passes.Delay.DepositRepairInternal.frame_opposite j d).symm.trans
    (congrArg (rot j) hi.symm)

/-- Whole-star cone law for every installed original native DELAY source. -/
theorem native_case_proof (j : Fin 4) (p : { a : NativeSrc // InStar j a }) :
    Case (.native j p) := by
  obtain ⟨a, hstar⟩ := p
  intro u e hu hpos
  change 0 < bondStrength Tile.Construction.Platform.TileNumbering.glue.interactionLaw
    (dlyRenderedTile j (nativeTile a)) u e at hpos
  obtain ⟨d,rfl⟩ := (rot j).surjective e
  obtain ⟨L,hX,hY⟩ := Tile.Construction.Orientation.Projection.positive_faces _ _ _ hpos
  rw [dlyRenderedTile_face] at hX
  simp only [Equiv.symm_apply_apply] at hX
  obtain ⟨g,hg,hgL⟩ := Option.map_eq_some_iff.mp hX
  have receive : u (rot j d.opposite) =
      some (Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered g j) := by
    rw [Tile.Construction.Passes.Delay.DepositRepairInternal.frame_opposite, hgL]
    exact hY
  cases a with
  | inl a =>
      rcases a with ⟨⟨μ,p,s,b⟩,i⟩
      rcases station_contact μ p s b i j d g hg u hu receive with back | child | fork
      · exact Or.inl (congrArg (rot j) back)
      · exact Or.inr (Or.inl (native_receiver_child j u d hu child))
      · have forkPositive : 0 <
          bondStrength Tile.Construction.Platform.TileNumbering.glue.interactionLaw
            (dlyRenderedTile j (Tile.Construction.Passes.Delay.Station.forkTile μ p s b)) u
                (rot j d) := by
          change 0 < bondStrength Tile.Construction.Platform.TileNumbering.glue.interactionLaw
            (dlyRenderedTile j ((stationList μ p s b)[i.val]'i.isLt).2)
            u (rot j d) at hpos
          rw [fork.1] at hpos
          exact hpos
        rcases DecisionFork.fork_positive_contact μ p s b j u (rot j d) hu forkPositive
          with back | lo | idle | deposit
        · exact Or.inl (back.trans (congrArg (rot j) fork.2.symm))
        · apply Or.inr
          apply Or.inl
          apply source_child j (.inl (lu_index μ p (delta s b).2)) u (rot j d) hu
          · exact lo.1.symm
          · rw [lu_index_input]
            have hz : rot j zm = zm := by fin_cases j <;> rfl
            rw [hz]
            exact lo.2
        · obtain ⟨phase,hkey,ht,hi⟩ := idle
          obtain ⟨a,ha,hinput⟩ := idle_reset_native_child μ p (delta s b).2 phase hkey
          apply Or.inr
          apply Or.inl
          apply source_child j a u (rot j d) hu
          · rw [ha]
            exact ht.symm
          · rw [hinput]
            exact hi
        · obtain ⟨a,_hmode,_hparity,_hstate,ht,hi⟩ := deposit
          apply Or.inr
          apply Or.inr
          apply Or.inl
          refine ⟨a,j,ht.symm,?_⟩
          rw [Tile.Construction.Passes.Delay.DepositRepairInternal.newInputFace_first]
          exact hi
  | inr a =>
      rcases a with ⟨⟨μ,p,s⟩,r⟩
      rcases route_contact μ p s r j u d g hstar hu hg receive with back | child
      · exact Or.inl (congrArg (rot j) back)
      · exact Or.inr (Or.inl (native_receiver_child j u d hu child))

end

end Tile.Construction.Orientation.Delay



end

section
open Tile in
open Tile.Construction in
open Tile.Construction.Orientation in
open Tile.Construction.Orientation.Delay in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Checker.FiniteSingletonTrace in
open Tile.Checker.TreeStock in
open Tile.Construction.Passes.Delay.Control in
open Tile.Construction.Passes.Delay.Core in
open Tile.Construction.Passes.Delay.StructuralRouteGeometry in
open Tile.Construction.Passes.Delay.StructuralRoutePrefix in
open Tile.Construction.Passes.Delay.StructuralRouteContinuation in
open Tile.Construction.Passes.Delay.StructuralRouteRoles in
open Tile.Construction.Passes.Delay.PrefixReceivers in
open Tile.Construction.Passes.Delay.SegmentGeometry in
open Tile.Construction.Passes.Delay.HeadGeometry in
open Tile.Construction.Passes.Delay.Stage.J (refDly) in
open Tile.Construction.Passes.Delay.DepositFBoundary (dlyRenderedTile) in
open Tile.Construction.Passes.Delay.DepositRepairStock (starInventory) in
open Tile.Construction.Passes.Out.OutgoingSource.PaperStatic (nonblankStock) in
open Tile.Construction.Passes.Delay.Reader in
open Tile.Construction.Passes.Delay.Store in
open Tile.Construction.Passes.Delay.Return in
open Tile.Construction.Passes.Delay.Station in
open Tile.Construction.Passes.Delay.Guide in
open Tile.Construction.Passes.Delay.PassRouteRun in
open Tile.Construction.Passes.Delay.StoreRun in
open Tile.Construction.Passes.Delay.DepositRepairStock (PortCover) in
open Tile.Construction.Passes.Delay.Reader in
open Tile.Construction.Passes.Delay.Station in
open Tile.Construction.Passes.Delay.DepositRepairStock in
open Tile.Construction.Passes.Delay.DepositRepairInternal in
open Tile.Construction.Passes.Delay.DepositFBoundary in
open Tile.Construction.Passes.Delay.DepositTravelBoundary in
open Tile.Construction.Travel.TrvStationOrient (strTile) in
open Tile.Construction.Passes.Lift.Lift1J (Ent readerTileL) in
open Tile.Construction.Travel.J (entsT) in
open Tile.Construction.Travel.TrvControl (written) in
theorem solution :
    ∀ (j : Fin 4) (p : { a : NativeSrc // InStar j a }),
    Case (.native j p) :=
  @Tile.Construction.Orientation.Delay.native_case_proof
end
