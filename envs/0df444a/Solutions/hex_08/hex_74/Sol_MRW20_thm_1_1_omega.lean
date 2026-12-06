-- Prove2me | solution 1 for MRW20.thm_1_1_omega
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-14T01:59:08.047206+00:00
-- url     : https://prove2.me/submissions/f1e5df72-5e05-41c7-bf8d-60dc856ae7be

import Definitions.hex_5f.hex_e8.Def_Tile_Geometry_Planar_Visibility
import Mathlib.Data.Int.Interval
import Definitions.hex_0d.hex_41.Def_Tile_Geometry_Planar_SeedBounds
import Definitions.hex_9f.hex_fa.Def_Tile_ATAM_OneCell
import Definitions.hex_fe.hex_bb.Def_Tile_Model_Dynamics
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Set.Finite.Basic
import Definitions.hex_8a.hex_66.Def_Tile_ATAM_System
import Definitions.hex_1b.hex_24.Def_Tile_ATAM_Sequence
import Definitions.hex_9d.hex_d0.Def_Tile_ATAM_FiniteRun
import Definitions.hex_19.hex_b8.Def_Tile_ATAM_Replay
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fin.VecNotation
import Definitions.hex_a4.hex_e4.Def_Tile_ATAM_Paths_Typed
import Definitions.hex_79.hex_a1.Def_Tile_ATAM_SingletonRoot
import Definitions.hex_a3.hex_ca.Def_Tile_ATAM_Paths_Anchored
import Definitions.hex_2f.hex_e3.Def_Tile_ATAM_Paths_Pump
import Definitions.hex_12.hex_81.Def_Tile_ATAM_Paths_Compatible
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Data.Set.Card
import Definitions.hex_14.hex_9f.Def_Tile_ATAM_Transport2D
import Definitions.hex_53.hex_33.Def_Tile_MRW20_Definitions
import Definitions.hex_47.hex_58.Def_Tile_MRW20_Transport
import Definitions.hex_2c.hex_74.Def_Tile_MRW20_Spans
import Definitions.hex_47.hex_29.Def_Tile_MRW20_Count_Cone
import Definitions.hex_63.hex_5d.Def_Tile_MRW20_Main
import Theorems.hex_51.hex_48.Thm_MRW20_thm_4_6

set_option autoImplicit false
set_option relaxedAutoImplicit false

-- source: Tile.Geometry.Planar.SeedBounds
section

namespace Tile

namespace Geometry

namespace Planar

open Finset

/-- One grid step changes coordinate `i` by at most one. -/
theorem Adjacent.coord_le {p q : Position 2} (h : Adjacent p q) (i : Fin 2) :
    q i ≤ p i + 1 ∧ p i ≤ q i + 1 := by
  rcases h with ⟨e, rfl⟩
  simp only [Position.translate_apply]
  have h1 : -1 ≤ e.step i ∧ e.step i ≤ 1 := by
    unfold Direction.step
    by_cases hax : i = e.axis
    · subst hax
      cases e.sign <;> simp [AxisSign.coefficient]
    · simp [hax]
  omega

/-- Discrete intermediate values: along a walk inside `V` from `a` to `b`, every integer
between the `i`-th coordinates of `a` and `b` is the `i`-th coordinate of a member of `V`. -/
theorem exists_mem_coord_eq_of_reflTransGen (V : Finset (Position 2)) (i : Fin 2)
    {a b : Position 2} (ha : a ∈ V)
    (hab : Relation.ReflTransGen (fun p q => p ∈ V ∧ q ∈ V ∧ Adjacent p q) a b)
    {k : ℤ} (hak : a i ≤ k) (hkb : k ≤ b i) : ∃ v ∈ V, v i = k := by
  revert hkb
  induction hab with
  | refl => intro hkb; exact ⟨a, ha, le_antisymm hak hkb⟩
  | @tail q q' _ hstep ih =>
    intro hkb
    obtain ⟨_, hq', hadj⟩ := hstep
    by_cases hk : k ≤ q i
    · exact ih hk
    · have := (Adjacent.coord_le hadj i).1
      exact ⟨q', hq', by omega⟩

/-- The `i`-th coordinate span of a nonempty connected `V` is at most `|V| − 1`. -/
theorem coord_span_le (V : Finset (Position 2)) (hV : UnitConnected V) (i : Fin 2)
    {a b : Position 2} (ha : a ∈ V) (hb : b ∈ V) : b i - a i ≤ (V.card : ℤ) - 1 := by
  by_cases hle : a i ≤ b i
  · -- every integer of `[a i, b i]` is a coordinate of `V`
    have hsub : Icc (a i) (b i) ⊆ V.image (fun v => v i) := by
      intro k hk
      rw [mem_Icc] at hk
      obtain ⟨v, hv, hvk⟩ :=
        exists_mem_coord_eq_of_reflTransGen V i ha (hV a ha b hb) hk.1 hk.2
      exact mem_image.2 ⟨v, hv, hvk⟩
    have h1 := card_le_card hsub
    have h2 : (V.image (fun v => v i)).card ≤ V.card := card_image_le
    rw [Int.card_Icc] at h1
    omega
  · have : 1 ≤ V.card := card_pos.2 ⟨a, ha⟩
    omega

end Planar

end Geometry

end Tile



end

-- source: Tile.ATAM.System
section

namespace Tile

namespace ATAM

namespace System

variable {d : ℕ} {Label : Type*} [DecidableEq Label]

/-- Exact local/global normal form for the paper's stable one-tile relation. -/
theorem oneStep_iff_exists_canAttach (S : System d Label)
    (before after : S.State) :
    S.OneStep before after ↔
      ∃ p tile, ∃ h : S.CanAttach before p tile,
        after = S.attachState before p tile h := by
  constructor
  · intro hstep
    rcases hstep with ⟨p, tile, htile, hfree, hafter⟩
    have hstrength :
        S.temperature ≤ attachmentStrength S.glue.interactionLaw before.1 p tile := by
      apply (stable_place_iff_attachmentStrength
        before.2.2.2 before.2.2.1.nonempty hfree).mp
      rw [← hafter]
      exact after.2.2.2
    let hattach : S.CanAttach before p tile := ⟨htile, hfree, hstrength⟩
    refine ⟨p, tile, hattach, ?_⟩
    apply Subtype.ext
    rw [S.attachState_val before p tile hattach]
    exact hafter
  · rintro ⟨p, tile, hattach, rfl⟩
    exact S.canAttach_oneStep before p tile hattach

end System

end ATAM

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

/-- Append one genuine attachment to an explicit run. -/
theorem snoc (S : System d Label)
    {before middle finish : S.State} {placements : List S.Placement}
    (run : S.PlacementRun before placements middle)
    {placement : S.Placement}
    (enabled : S.CanAttach middle placement.position placement.tile)
    (hfinish : finish =
      S.attachState middle placement.position placement.tile enabled) :
    S.PlacementRun before (placements ++ [placement]) finish := by
  subst finish
  induction run with
  | nil =>
      simp only [List.nil_append]
      exact PlacementRun.cons enabled (PlacementRun.nil _)
  | @cons first middle firstPlacement rest firstEnabled tail ih =>
      simp only [List.cons_append]
      exact PlacementRun.cons firstEnabled (ih enabled)

/-- Every ordinary finite production has an explicit chronological placement
list. -/
theorem exists_of_finiteProduces (S : System d Label)
    {before finish : S.State} (run : S.FiniteProduces before finish) :
    ∃ placements : List S.Placement,
      S.PlacementRun before placements finish := by
  change Relation.ReflTransGen S.OneStep before finish at run
  induction run with
  | refl => exact ⟨[], PlacementRun.nil _⟩
  | @tail middle last hprefix step ih =>
      rcases ih with ⟨placements, hplacements⟩
      rcases (S.oneStep_iff_exists_canAttach middle last).mp step with
        ⟨p, tile, enabled, hfinish⟩
      let placement : S.Placement := ⟨p, tile⟩
      exact ⟨placements ++ [placement],
        hplacements.snoc S enabled hfinish⟩

end PlacementRun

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

end TypedWord

namespace TypedPath

variable {law : Model.InteractionLaw PortState}

theorem head_mem (P : TypedPath d law) : P.head ∈ P.nodes := List.head_mem _

theorem take_subset (P : TypedPath d law) (n : ℕ) (hn : 0 < n) :
    ∀ x ∈ (P.take n hn).nodes, x ∈ P.nodes :=
  fun _ hx => List.mem_of_mem_take hx

theorem take_last (P : TypedPath d law) (n : ℕ) (hn : 0 < n) (hle : n ≤ P.nodes.length) :
    (P.take n hn).last = P.nodes[n - 1]'(by omega) := by
  unfold last
  rw [List.getLast_eq_getElem]
  simp [List.getElem_take, List.length_take, Nat.min_eq_left hle]

end TypedPath

namespace TypedRay

variable {law : Model.InteractionLaw PortState}

end TypedRay

/-- A positive route step changes every coordinate by at most one (child side). -/
theorem PositiveRouteStep.coord_le {law : Model.InteractionLaw PortState}
    {parent child : Node d PortState} (h : PositiveRouteStep law parent child)
    (i : Fin d) : child.1 i ≤ parent.1 i + 1 := by
  rcases h with ⟨e, hpos, _⟩
  have hi := congrFun hpos i
  simp only [Position.translate_apply] at hi
  have hstep : -1 ≤ e.step i := by
    unfold Direction.step
    by_cases hax : i = e.axis
    · subst hax
      cases e.sign <;> simp [AxisSign.coefficient]
    · simp [hax]
  omega

/-- A positive route step changes every coordinate by at most one (parent side). -/
theorem PositiveRouteStep.le_coord {law : Model.InteractionLaw PortState}
    {parent child : Node d PortState} (h : PositiveRouteStep law parent child)
    (i : Fin d) : parent.1 i ≤ child.1 i + 1 := by
  rcases h with ⟨e, hpos, _⟩
  have hi := congrFun hpos i
  simp only [Position.translate_apply] at hi
  have hstep : e.step i ≤ 1 := by
    unfold Direction.step
    by_cases hax : i = e.axis
    · subst hax
      cases e.sign <;> simp [AxisSign.coefficient]
    · simp [hax]
  omega

/-- **PATH6 (generic part).** The first index of a word satisfying a decidable position
predicate: if some node satisfies it, there is an index `s` whose node satisfies it while
no earlier node does. -/
theorem TypedWord.exists_firstIndex (w : TypedWord d PortState)
    (q : Position d → Prop) [DecidablePred q] (h : ∃ n ∈ w, q n.1) :
    ∃ s, ∃ hs : s < w.length, q (w[s]).1 ∧
      ∀ k (hk : k < s), ¬ q (w[k]'(hk.trans hs)).1 := by
  have hlt : w.findIdx (fun n => decide (q n.1)) < w.length :=
    List.findIdx_lt_length_of_exists (by simpa using h)
  refine ⟨_, hlt, ?_, ?_⟩
  · simpa using List.findIdx_getElem (w := hlt)
  · intro k hk
    simpa using List.not_of_lt_findIdx hk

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

namespace RayAnchored

variable {S : System d Label} {α : S.State} {parent : Node d (GluePort Label)}
  {r : TypedRay d S.glue.interactionLaw}

end RayAnchored

namespace Example

end Example

end Paths

end ATAM

end Tile



end

-- source: Tile.ATAM.Transport2D
section

namespace Tile

namespace ATAM

namespace Transport2D

open Geometry Paths

theorem abs_coefficient (s : AxisSign) : |s.coefficient| = 1 := by
  cases s <;> simp [AxisSign.coefficient]

namespace LatticeSymmetry

variable {d : ℕ}

variable (g : LatticeSymmetry d)

/-- Differences of image points are linear images of differences. -/
theorem pos_sub_pos (p q : Position d) : g.pos p - g.pos q = g.lin (p - q) := by
  funext i
  simp only [Pi.sub_apply, pos_apply, lin_apply]
  ring

/-- The linear part commutes with natural multiples. -/
theorem lin_nsmul (k : ℕ) (v : Position d) : g.lin (k • v) = k • g.lin v := by
  funext i
  simp only [lin_apply, Pi.smul_apply, nsmul_eq_mul]
  ring

/-- A shift-free symmetry permutes absolute coordinate values. -/
theorem abs_pos_apply (hshift : g.shift = 0) (p : Position d) (i : Fin d) :
    |g.pos p i| = |p (g.perm.symm i)| := by
  simp [hshift, abs_mul, abs_coefficient]

variable {PortState : Type*}

@[simp]
theorem symm_node_node (n : Node d PortState) : g.symm.node (g.node n) = n := by
  simp [node]

/-- One directional contribution is invariant. -/
theorem contribution_map (law : Model.InteractionLaw PortState)
    (α : RawAssembly d PortState) (p : Position d) (t : TileType d PortState)
    (e : Direction d) :
    contribution law (g.assembly α) (g.pos p) (g.tile t) (g.dir e) =
      contribution law α p t e := by
  unfold contribution
  rw [← g.pos_step e p, assembly_apply_pos]
  cases α (Position.translate e.step p) with
  | none => rfl
  | some u => exact g.bondStrength_tile law t u e

/-- The total attachment strength is invariant (sum reindexed by `dirEquiv`). -/
theorem attachmentStrength_map (law : Model.InteractionLaw PortState)
    (α : RawAssembly d PortState) (p : Position d) (t : TileType d PortState) :
    attachmentStrength law (g.assembly α) (g.pos p) (g.tile t) =
      attachmentStrength law α p t := by
  unfold attachmentStrength
  exact (Fintype.sum_equiv g.dirEquiv
    (fun e => contribution law α p t e)
    (fun e => contribution law (g.assembly α) (g.pos p) (g.tile t) e)
    (fun e => (g.contribution_map law α p t e).symm)).symm

theorem vacant_iff (α : RawAssembly d PortState) (p : Position d) :
    Configuration.Vacant (g.assembly α) (g.pos p) ↔ Configuration.Vacant α p := by
  unfold Configuration.Vacant
  rw [assembly_apply_pos]
  simp

/-- The local threshold attachment test is invariant. -/
theorem enabledAt_iff (temperature : ℕ) (law : Model.InteractionLaw PortState)
    (α : RawAssembly d PortState) (p : Position d) (t : TileType d PortState) :
    EnabledAt temperature law (g.assembly α) (g.pos p) (g.tile t) ↔
      EnabledAt temperature law α p t := by
  unfold EnabledAt
  rw [vacant_iff, attachmentStrength_map]

theorem assembly_place (α : RawAssembly d PortState) (p : Position d)
    (t : TileType d PortState) :
    g.assembly (α.place p t) = (g.assembly α).place (g.pos p) (g.tile t) := by
  funext r
  by_cases hr : r = g.pos p
  · subst r
    simp [assembly, Configuration.place]
  · have hpre : g.symm.pos r ≠ p := by
      intro h
      apply hr
      rw [← h, pos_symm_pos]
    simp [assembly, Configuration.place, hr, hpre]

theorem ncard_support (α : RawAssembly d PortState) :
    (g.assembly α).support.ncard = α.support.ncard := by
  rw [support_assembly]
  exact Set.ncard_image_of_injective _ g.pos_injective

theorem card_tileSet (T : Finset (TileType d PortState)) : (g.tileSet T).card = T.card :=
  Finset.card_map _

variable {Label : Type*} [DecidableEq Label]

/-- **SL4.** `|T|` is unchanged. -/
theorem card_tileSet_system (S : System d Label) :
    (g.system S).tileSet.card = S.tileSet.card :=
  g.card_tileSet S.tileSet

/-- **SL4.** `|σ|` (number of seed tiles) is unchanged. -/
theorem ncard_seed_system (S : System d Label) :
    (g.system S).seed.support.ncard = S.seed.support.ncard :=
  g.ncard_support S.seed

@[simp]
theorem unstate_state (S : System d Label) (α : S.State) : g.unstate S (g.state S α) = α :=
  Subtype.ext (by simp)

@[simp]
theorem state_unstate (S : System d Label) (β : (g.system S).State) :
    g.state S (g.unstate S β) = β :=
  Subtype.ext (by simp)

theorem canAttach_iff (S : System d Label) (α : S.State) (p : Position d)
    (t : TileType d (GluePort Label)) :
    (g.system S).CanAttach (g.state S α) (g.pos p) (g.tile t) ↔ S.CanAttach α p t := by
  change (g.tile t ∈ g.tileSet S.tileSet ∧
      EnabledAt S.temperature S.glue.interactionLaw (g.assembly α.1) (g.pos p) (g.tile t)) ↔
    t ∈ S.tileSet ∧ EnabledAt S.temperature S.glue.interactionLaw α.1 p t
  rw [tile_mem_tileSet_iff, enabledAt_iff]

theorem canAttach_unstate_iff (S : System d Label) (β : (g.system S).State) (p : Position d)
    (t : TileType d (GluePort Label)) :
    S.CanAttach (g.unstate S β) (g.symm.pos p) (g.symm.tile t) ↔
      (g.system S).CanAttach β p t := by
  have h := (g.canAttach_iff S (g.unstate S β) (g.symm.pos p) (g.symm.tile t)).symm
  simpa using h

theorem attachState_map (S : System d Label) (α : S.State) (p : Position d)
    (t : TileType d (GluePort Label)) (h : S.CanAttach α p t) :
    (g.system S).attachState (g.state S α) (g.pos p) (g.tile t)
        ((g.canAttach_iff S α p t).mpr h) =
      g.state S (S.attachState α p t h) := by
  apply Subtype.ext
  simp only [state_val, System.attachState_val]
  exact (g.assembly_place α.1 p t).symm

theorem attachState_unstate (S : System d Label) (β : (g.system S).State) (p : Position d)
    (t : TileType d (GluePort Label)) (h : (g.system S).CanAttach β p t) :
    g.unstate S ((g.system S).attachState β p t h) =
      S.attachState (g.unstate S β) (g.symm.pos p) (g.symm.tile t)
        ((g.canAttach_unstate_iff S β p t).mpr h) := by
  apply Subtype.ext
  simp only [unstate_val, System.attachState_val]
  exact g.symm.assembly_place β.1 p t

theorem placementRun_map (S : System d Label) {α β : S.State} {zs : List S.Placement}
    (run : S.PlacementRun α zs β) :
    (g.system S).PlacementRun (g.state S α) (zs.map (g.placement S)) (g.state S β) := by
  induction run with
  | nil => exact System.PlacementRun.nil _
  | @cons before finish z rest enabled tail ih =>
      let enabled' := (g.canAttach_iff S before z.position z.tile).mpr enabled
      have tail' : (g.system S).PlacementRun
          ((g.system S).attachState (g.state S before) (g.pos z.position) (g.tile z.tile)
            enabled') (rest.map (g.placement S)) (g.state S finish) := by
        rw [g.attachState_map S before z.position z.tile enabled]
        exact ih
      simpa [placement] using System.PlacementRun.cons enabled' tail'

theorem placementRun_unmap (S : System d Label) {α β : (g.system S).State}
    {zs : List (g.system S).Placement} (run : (g.system S).PlacementRun α zs β) :
    S.PlacementRun (g.unstate S α) (zs.map (g.unplacement S)) (g.unstate S β) := by
  induction run with
  | nil => exact System.PlacementRun.nil _
  | @cons before finish z rest enabled tail ih =>
      let enabled' := (g.canAttach_unstate_iff S before z.position z.tile).mpr enabled
      have tail' : S.PlacementRun
          (S.attachState (g.unstate S before) (g.symm.pos z.position) (g.symm.tile z.tile)
            enabled') (rest.map (g.unplacement S)) (g.unstate S finish) := by
        rw [← g.attachState_unstate S before z.position z.tile enabled]
        exact ih
      simpa [unplacement] using System.PlacementRun.cons enabled' tail'

/-- **SL4.** Finite production is exactly invariant. -/
theorem finiteProduces_iff (S : System d Label) (α β : S.State) :
    (g.system S).FiniteProduces (g.state S α) (g.state S β) ↔ S.FiniteProduces α β := by
  constructor
  · intro h
    rcases System.PlacementRun.exists_of_finiteProduces (g.system S) h with ⟨zs, run⟩
    simpa using (g.placementRun_unmap S run).toFiniteProduces S
  · intro h
    rcases System.PlacementRun.exists_of_finiteProduces S h with ⟨zs, run⟩
    exact (g.placementRun_map S run).toFiniteProduces (g.system S)

section Paths

variable {law : Model.InteractionLaw PortState}

/-- One oriented positive bond step is exactly invariant. -/
theorem positiveRouteStep_iff (a b : Node d PortState) :
    PositiveRouteStep law (g.node a) (g.node b) ↔ PositiveRouteStep law a b := by
  refine ⟨fun h => ?_, g.positiveRouteStep_map⟩
  simpa using g.symm.positiveRouteStep_map h

theorem path_head (P : TypedPath d law) : (g.path P).head = g.node P.head := by
  simp [TypedPath.head, List.head_map]

theorem path_last (P : TypedPath d law) : (g.path P).last = g.node P.last := by
  simp [TypedPath.last, List.getLast_map]

/-- A typed conflict is exactly invariant. -/
theorem conflict_iff (α : RawAssembly d PortState) (w : TypedWord d PortState) :
    TypedWord.Conflict (g.assembly α) (w.map g.node) ↔ TypedWord.Conflict α w := by
  constructor
  · rintro ⟨n, hn, t, ht, hne⟩
    rcases List.mem_map.mp hn with ⟨m, hm, rfl⟩
    refine ⟨m, hm, g.symm.tile t, ?_, ?_⟩
    · have h := congrArg (Option.map g.symm.tile) ht
      simpa [assembly, Option.map_map, Function.comp_def] using h
    · intro heq
      apply hne
      simp [← heq]
  · rintro ⟨n, hn, t, ht, hne⟩
    refine ⟨g.node n, List.mem_map.mpr ⟨n, hn, rfl⟩, g.tile t, ?_, ?_⟩
    · simp [ht]
    · intro heq
      exact hne (g.tile_injective heq)

/-- The pump word of an image path is the image of the pump word: the pumping vector is
transported by the linear part (P8-2 Step 8, `f(z + n v) = f(z) + n R v`). -/
theorem path_pumpWord (P : TypedPath d law) (i j : ℕ) (hij : i < j)
    (hj : j < P.nodes.length) :
    (g.path P).pumpWord i j hij (by simpa using hj) =
      fun n => g.node (P.pumpWord i j hij hj n) := by
  funext n
  unfold TypedPath.pumpWord
  by_cases hn : n ≤ i
  · simp [hn]
  · simp only [hn, dif_neg, not_false_eq_true, path_nodes, List.getElem_map]
    simp only [Node.translate, node, TypedPath.pumpVector, path_nodes, List.getElem_map,
      g.pos_translate, g.lin_nsmul, g.pos_sub_pos]

end Paths

section Anchored

/-- **SL4.** Anchoring of a typed path at a legal state is exactly invariant. -/
theorem anchored_iff (S : System d Label) (α : S.State) (parent : Node d (GluePort Label))
    (P : TypedPath d S.glue.interactionLaw) :
    Anchored (g.system S) (g.state S α) (g.node parent) (g.path P) ↔
      Anchored S α parent P := by
  constructor
  · intro h
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact (g.assembly_pos_eq_some_iff α.1 parent.1 parent.2).mp h.parent_occupied
    · have hs : PositiveRouteStep S.glue.interactionLaw (g.node parent) (g.node P.head) := by
        rw [← path_head]
        exact h.parent_step
      exact (g.positiveRouteStep_iff parent P.head).mp hs
    · intro n hn
      exact (g.tile_mem_tileSet_iff S.tileSet n.2).mp
        (h.inventory (g.node n) (List.mem_map.mpr ⟨n, hn, rfl⟩))
    · intro n hn
      exact (g.vacant_iff α.1 n.1).mp (h.vacant (g.node n) (List.mem_map.mpr ⟨n, hn, rfl⟩))
  · intro h
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact (g.assembly_pos_eq_some_iff α.1 parent.1 parent.2).mpr h.parent_occupied
    · show PositiveRouteStep S.glue.interactionLaw (g.node parent) (g.path P).head
      rw [path_head]
      exact (g.positiveRouteStep_iff parent P.head).mpr h.parent_step
    · intro n hn
      rcases List.mem_map.mp hn with ⟨m, hm, rfl⟩
      exact (g.tile_mem_tileSet_iff S.tileSet m.2).mpr (h.inventory m hm)
    · intro n hn
      rcases List.mem_map.mp hn with ⟨m, hm, rfl⟩
      exact (g.vacant_iff α.1 m.1).mpr (h.vacant m hm)

/-- **SL4.** Producible (seed-anchored) paths correspond: `P` is anchored at the seed of
`S` through `parent` iff its image is anchored at the seed of the image system through the
image parent. -/
theorem seedAnchored_iff (S : System d Label) (parent : Node d (GluePort Label))
    (P : TypedPath d S.glue.interactionLaw) :
    SeedAnchored (g.system S) (g.node parent) (g.path P) ↔ SeedAnchored S parent P :=
  g.anchored_iff S S.seedState parent P

/-- **SL4.** Anchoring of a typed ray is exactly invariant. -/
theorem rayAnchored_iff (S : System d Label) (α : S.State) (parent : Node d (GluePort Label))
    (R : TypedRay d S.glue.interactionLaw) :
    RayAnchored (g.system S) (g.state S α) (g.node parent) (g.ray R) ↔
      RayAnchored S α parent R := by
  constructor
  · intro h
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact (g.assembly_pos_eq_some_iff α.1 parent.1 parent.2).mp h.parent_occupied
    · exact (g.positiveRouteStep_iff parent (R.node 0)).mp h.parent_step
    · intro n
      exact (g.tile_mem_tileSet_iff S.tileSet _).mp (h.inventory n)
    · intro n
      exact (g.vacant_iff α.1 _).mp (h.vacant n)
  · intro h
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact (g.assembly_pos_eq_some_iff α.1 parent.1 parent.2).mpr h.parent_occupied
    · exact (g.positiveRouteStep_iff parent (R.node 0)).mpr h.parent_step
    · intro n
      exact (g.tile_mem_tileSet_iff S.tileSet _).mpr (h.inventory n)
    · intro n
      exact (g.vacant_iff α.1 _).mpr (h.vacant n)

/-- Inventory membership read through the inverse tile map. -/
theorem symm_tile_mem_iff (S : System d Label) (t : TileType d (GluePort Label)) :
    g.symm.tile t ∈ S.tileSet ↔ t ∈ (g.system S).tileSet := by
  have h := g.tile_mem_tileSet_iff S.tileSet (g.symm.tile t)
  rw [tile_symm_tile] at h
  exact h.symm

/-- **SL4.** Anchoring of an arbitrary ray of the image system, read back through the
inverse maps. -/
theorem rayAnchored_unstate_iff (S : System d Label) (β : (g.system S).State)
    (parent : Node d (GluePort Label)) (Q : TypedRay d (g.system S).glue.interactionLaw) :
    RayAnchored S (g.unstate S β) (g.symm.node parent) (g.symm.ray Q) ↔
      RayAnchored (g.system S) β parent Q := by
  constructor
  · intro h
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact (g.symm.assembly_pos_eq_some_iff β.1 parent.1 parent.2).mp h.parent_occupied
    · exact (g.symm.positiveRouteStep_iff parent (Q.node 0)).mp h.parent_step
    · intro n
      exact (g.symm_tile_mem_iff S _).mp (h.inventory n)
    · intro n
      exact (g.symm.vacant_iff β.1 _).mp (h.vacant n)
  · intro h
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact (g.symm.assembly_pos_eq_some_iff β.1 parent.1 parent.2).mpr h.parent_occupied
    · exact (g.symm.positiveRouteStep_iff parent (Q.node 0)).mpr h.parent_step
    · intro n
      exact (g.symm_tile_mem_iff S _).mpr (h.inventory n)
    · intro n
      exact (g.symm.vacant_iff β.1 _).mpr (h.vacant n)

end Anchored

end LatticeSymmetry

namespace LatticeSymmetry

@[simp]
theorem translation_pos {d : ℕ} (v p : Position d) :
    (translation v).pos p = Position.translate v p := by
  funext i
  simp [translation, Position.translate, AxisSign.coefficient, add_comm]

theorem d4_shift (km : Fin 4 × Bool) : (d4 km).shift = 0 := by
  rcases km with ⟨k, m⟩
  fin_cases k <;> cases m <;> rfl

theorem rotation_toEast_pos_zero (a : Fin 2) (s : AxisSign) (v : Position 2) :
    (rotation (toEast a s)).pos v 0 = s.coefficient * v a := by
  fin_cases a <;> cases s <;>
    simp [rotation, toEast, d4, AxisSign.coefficient]

/-- The rotation `toEast a s` reads its second target coordinate from the axis other than
`a`. -/
theorem rotation_toEast_perm_symm_one (a : Fin 2) (s : AxisSign) :
    (rotation (toEast a s)).perm.symm 1 ≠ a := by
  fin_cases a <;> cases s <;> simp [rotation, toEast, d4]

/-- A shift-free symmetry fixes the origin. -/
theorem pos_zero {d : ℕ} (g : LatticeSymmetry d) (hshift : g.shift = 0) : g.pos 0 = 0 := by
  funext i
  simp [hshift]

open Geometry.Planar

end LatticeSymmetry

namespace Example

open LatticeSymmetry

end Example

end Transport2D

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

-- source: Tile.MRW20.Transport
section

namespace Tile

namespace MRW20

open Geometry ATAM ATAM.Paths ATAM.Paths.TypedWord ATAM.Transport2D

open ATAM.Transport2D.LatticeSymmetry

variable {d : ℕ} {Label : Type*} [DecidableEq Label]

/-- Finite production from the seed, read through the inverse state map. -/
theorem finiteProduces_seed_unstate_iff (g : LatticeSymmetry d) (S : System d Label)
    (β : (g.system S).State) :
    S.FiniteProduces S.seedState (g.unstate S β) ↔
      (g.system S).FiniteProduces (g.system S).seedState β := by
  have h := g.finiteProduces_iff S S.seedState (g.unstate S β)
  rw [state_seedState, state_unstate] at h
  exact h.symm

/-- **SL4 (B4).** Fragility of a finite path is exactly invariant. -/
theorem fragilePath_transport_iff (g : LatticeSymmetry d) (S : System d Label)
    (P : TypedPath d S.glue.interactionLaw) :
    FragilePath (g.system S) (g.path P) ↔ FragilePath S P := by
  constructor
  · rintro ⟨β, hβ, hc⟩
    refine ⟨g.unstate S β, (finiteProduces_seed_unstate_iff g S β).mpr hβ, ?_⟩
    apply (g.conflict_iff (g.unstate S β).1 P.nodes).mp
    have hc' : Conflict β.1 (P.nodes.map g.node) := hc
    simpa using hc'
  · rintro ⟨β, hβ, hc⟩
    refine ⟨g.state S β, ?_, ?_⟩
    · rw [← state_seedState]
      exact (g.finiteProduces_iff S S.seedState β).mpr hβ
    · exact (g.conflict_iff β.1 P.nodes).mpr hc

/-- **SL4 (B10).** Pumping at `(i, j)` is exactly invariant, with the same indices; the
pumping vector is transported by the linear part. -/
theorem pumpsAt_transport_iff (g : LatticeSymmetry d) (S : System d Label)
    (P : TypedPath d S.glue.interactionLaw) (i j : ℕ) (hij : i < j)
    (hj : j < P.nodes.length) :
    PumpsAt (g.system S) (g.path P) i j hij (by simpa using hj) ↔ PumpsAt S P i j hij hj := by
  constructor
  · rintro ⟨parent, Q, hQ, hanch⟩
    refine ⟨g.symm.node parent, g.symm.ray Q, ?_, ?_⟩
    · funext n
      have h := (congrFun hQ n).trans (congrFun (g.path_pumpWord P i j hij hj) n)
      show g.symm.node (Q.node n) = _
      rw [h]
      simp only [symm_node_node]
    · have h := (g.rayAnchored_unstate_iff S (g.system S).seedState parent Q).mpr hanch
      have e : g.unstate S (g.system S).seedState = S.seedState := g.unstate_state S S.seedState
      rw [e] at h
      exact h
  · rintro ⟨parent, Q, hQ, hanch⟩
    refine ⟨g.node parent, g.ray Q, ?_, (g.rayAnchored_iff S S.seedState parent Q).mpr hanch⟩
    funext n
    refine Eq.trans ?_ (congrFun (g.path_pumpWord P i j hij hj) n).symm
    show g.node (Q.node n) = g.node (P.pumpWord i j hij hj n)
    rw [hQ]

/-- **SL4 (B10).** Pumpability of a finite path is exactly invariant. -/
theorem pumpable_transport_iff (g : LatticeSymmetry d) (S : System d Label)
    (P : TypedPath d S.glue.interactionLaw) :
    Pumpable (g.system S) (g.path P) ↔ Pumpable S P := by
  constructor
  · rintro ⟨i, j, hij, hj, h⟩
    have hj' : j < P.nodes.length := by simpa using hj
    exact ⟨i, j, hij, hj', (pumpsAt_transport_iff g S P i j hij hj').mp h⟩
  · rintro ⟨i, j, hij, hj, h⟩
    exact ⟨i, j, hij, by simpa using hj, (pumpsAt_transport_iff g S P i j hij hj).mpr h⟩

/-- **SL4.** The conclusion of Theorem 1.1 is exactly invariant. -/
theorem pumpableOrFragile_transport_iff (g : LatticeSymmetry d) (S : System d Label)
    (P : TypedPath d S.glue.interactionLaw) :
    (Pumpable (g.system S) (g.path P) ∨ FragilePath (g.system S) (g.path P)) ↔
      (Pumpable S P ∨ FragilePath S P) := by
  rw [pumpable_transport_iff, fragilePath_transport_iff]

/-- The pump word of a prefix that contains index `j` is the pump word of the path. -/
theorem pumpWord_take {PortState : Type*} {law : Model.InteractionLaw PortState} (P : TypedPath d law)
    (n : ℕ) (hn : 0 < n) (i j : ℕ) (hij : i < j) (hj : j < (P.take n hn).nodes.length) :
    (P.take n hn).pumpWord i j hij hj =
      P.pumpWord i j hij (lt_of_lt_of_le hj (by simp)) := by
  funext m
  unfold TypedPath.pumpWord TypedPath.pumpVector
  simp only [TypedPath.take_nodes, List.getElem_take]

theorem pumpable_of_prefix (S : System d Label) (P : TypedPath d S.glue.interactionLaw)
    (n : ℕ) (hn : 0 < n) (h : Pumpable S (P.take n hn)) : Pumpable S P := by
  rcases h with ⟨i, j, hij, hj, parent, Q, hQ, hanch⟩
  refine ⟨i, j, hij, lt_of_lt_of_le hj (by simp), parent, Q, ?_, hanch⟩
  rw [hQ, pumpWord_take]

theorem fragilePath_of_prefix (S : System d Label) (P : TypedPath d S.glue.interactionLaw)
    (n : ℕ) (hn : 0 < n) (h : FragilePath S (P.take n hn)) : FragilePath S P := by
  rcases h with ⟨β, hβ, hc⟩
  exact (fragilePath_of_subword S (P.take_subset n hn) hβ hc).2

/-- A ray extent witness is already a witness in one finite prefix (P8-2 Step 10). -/
theorem RayExtentAtLeast.prefixPath {PortState : Type*} {law : Model.InteractionLaw PortState}
    {R : TypedRay d law} {i : Fin d} {H : ℤ} (h : RayExtentAtLeast R i H) :
    ∃ N, ExtentAtLeast (R.prefixPath N).nodes i H := by
  rcases h with ⟨u, v, h⟩
  refine ⟨max u v, R.node u, ?_, R.node v, ?_, h⟩ <;>
    simp only [TypedRay.prefixPath_nodes, List.mem_map, List.mem_range]
  · exact ⟨u, by omega, rfl⟩
  · exact ⟨v, by omega, rfl⟩

/-- Extent at least `2M − 1` along some axis puts a node at distance at least `M` from the
first node along that axis (P8-2 Step 3: a path inside the closed square of radius
`M − 1` has extent at most `2M − 2`). -/
theorem exists_far_of_extentAtLeast {PortState : Type*} {law : Model.InteractionLaw PortState}
    (P : TypedPath d law) (i : Fin d) (M H : ℤ) (hH : 2 * M - 1 ≤ H)
    (h : ExtentAtLeast P.nodes i H) : ∃ n ∈ P.nodes, ∃ j, M ≤ |n.1 j - P.head.1 j| := by
  rcases h with ⟨a, ha, b, hb, hab⟩
  by_contra hcon
  simp only [not_exists, not_and, not_le] at hcon
  have h1 := hcon a ha i
  have h2 := hcon b hb i
  rw [abs_lt] at h1 h2
  rw [le_abs] at hab
  omega

/-- In normal form the last node is the unique easternmost node of `P`. -/
theorem EastCanonical.lt_last {S : System 2 Label} {P : TypedPath 2 S.glue.interactionLaw}
    {M R : ℤ} (h : EastCanonical S P M R) {n : Node 2 (GluePort Label)} (hn : n ∈ P.nodes)
    (hne : n ≠ P.last) : n.1 0 < P.last.1 0 := by
  have := h.inner n hn hne 0
  rw [abs_lt] at this
  rw [h.last_east]
  omega

/-- In normal form the last node is at least `M − R` east of every seed tile (Theorem 4.6's
distance hypothesis with `M = K + R`). -/
theorem EastCanonical.seed_margin {S : System 2 Label} {P : TypedPath 2 S.glue.interactionLaw}
    {M R : ℤ} (h : EastCanonical S P M R) {q : Position 2} (hq : q ∈ S.seed.support) :
    M - R ≤ P.last.1 0 - q 0 := by
  have := h.seed_box q hq 0
  rw [abs_le] at this
  rw [h.last_east]
  omega

/-- First index whose node is at Chebyshev distance at least `M` from `P₀`, with the
unit-step facts of P8-2 Step 3: the hit is on exactly one axis `a`, at distance exactly `M`
with sign `s`, every earlier node is strictly inside. -/
theorem exists_firstHit {PortState : Type*} {law : Model.InteractionLaw PortState}
    (P : TypedPath 2 law) (M : ℤ) (hM : 0 < M)
    (hfar : ∃ n ∈ P.nodes, ∃ i, M ≤ |n.1 i - P.head.1 i|) :
    ∃ b, ∃ hb : b < P.nodes.length, ∃ a : Fin 2, ∃ s : AxisSign,
      s.coefficient * ((P.nodes[b]).1 a - P.head.1 a) = M ∧
      (∀ j, j ≠ a → |(P.nodes[b]).1 j - P.head.1 j| < M) ∧
      ∀ k (hk : k < b), ∀ j, |(P.nodes[k]'(hk.trans hb)).1 j - P.head.1 j| < M := by
  rcases TypedWord.exists_firstIndex P.nodes (fun p => ∃ i, M ≤ |p i - P.head.1 i|) hfar with
    ⟨b, hb, hbq, hbefore⟩
  have hinside : ∀ k (hk : k < b), ∀ j,
      |(P.nodes[k]'(hk.trans hb)).1 j - P.head.1 j| < M := by
    intro k hk j
    have := hbefore k hk
    simp only [not_exists, not_le] at this
    exact this j
  obtain ⟨t, rfl⟩ : ∃ t, b = t + 1 := by
    rcases Nat.eq_zero_or_pos b with h0 | h0
    · subst h0
      exfalso
      rcases hbq with ⟨i, hi⟩
      rw [TypedPath.head_eq_getElem] at hi
      simp at hi
      omega
    · exact ⟨b - 1, by omega⟩
  rcases P.chain.getElem t hb with ⟨e, hpos, -⟩
  have hprev := hinside t (Nat.lt_succ_self t)
  have hcoord : ∀ j, (P.nodes[t]'(by omega)).1 j =
      e.step j + (P.nodes[t + 1]).1 j := fun j => by
    have := congrFun hpos j
    simp only [Position.translate_apply] at this
    exact this.symm
  have hoff : ∀ j, j ≠ e.axis → (P.nodes[t + 1]).1 j = (P.nodes[t]'(by omega)).1 j := by
    intro j hj
    rw [hcoord j]
    simp [Direction.step, hj]
  rcases hbq with ⟨i, hi⟩
  have hia : i = e.axis := by
    by_contra hne
    have := hprev i
    rw [← hoff i hne] at this
    omega
  have hsv : e.step i = 1 ∨ e.step i = -1 := by
    rw [hia, Direction.step_axis]
    cases e.sign <;> simp [AxisSign.coefficient]
  have hle : |(P.nodes[t + 1]).1 i - P.head.1 i| ≤ M := by
    have h1 := hprev i
    rw [hcoord i, abs_lt] at h1
    rw [abs_le]
    rcases hsv with hs | hs <;> rw [hs] at h1 <;> constructor <;> omega
  have heq : |(P.nodes[t + 1]).1 i - P.head.1 i| = M := le_antisymm hle hi
  have hother : ∀ j, j ≠ i → |(P.nodes[t + 1]).1 j - P.head.1 j| < M := by
    intro j hj
    rw [hoff j (by rw [← hia]; exact hj)]
    exact hprev j
  by_cases hs : 0 ≤ (P.nodes[t + 1]).1 i - P.head.1 i
  · refine ⟨t + 1, hb, i, .positive, ?_, hother, hinside⟩
    rw [abs_of_nonneg hs] at heq
    simp only [AxisSign.coefficient, one_mul]
    exact heq
  · refine ⟨t + 1, hb, i, .negative, ?_, hother, hinside⟩
    rw [abs_of_neg (lt_of_not_ge hs)] at heq
    simp only [AxisSign.coefficient]
    linarith

/-- **SL4 (node 37 normalization, existence form).**  Let `P` be anchored at the seed of
`S`, let the seed lie in the square of radius `R` around `P₀`, and let some node of `P` be
at distance at least `M > 0` from `P₀` along some axis.  Then for some prefix length `n`,
translation `v` and rotation `k`, the rotated translated prefix is anchored at the seed of
the rotated translated system and is in eastward normal form `EastCanonical … M R`
(mrw. 2429–2447: first exit, rotate, translate; P8-2 Steps 3–6). -/
theorem exists_eastCanonical (S : System 2 Label) (P : TypedPath 2 S.glue.interactionLaw)
    (parent : Node 2 (GluePort Label)) (hanch : SeedAnchored S parent P) (M R : ℤ)
    (hM : 0 < M) (hseed : ∀ q ∈ S.seed.support, ∀ i, |q i - P.head.1 i| ≤ R)
    (hfar : ∃ n ∈ P.nodes, ∃ i, M ≤ |n.1 i - P.head.1 i|) :
    ∃ n, ∃ hn : 0 < n, n ≤ P.nodes.length ∧ ∃ v : Position 2, ∃ k : Fin 4,
      SeedAnchored ((rotation k).system ((LatticeSymmetry.translation v).system S))
        ((rotation k).node ((LatticeSymmetry.translation v).node parent))
        ((rotation k).path ((LatticeSymmetry.translation v).path (P.take n hn))) ∧
      EastCanonical ((rotation k).system ((LatticeSymmetry.translation v).system S))
        ((rotation k).path ((LatticeSymmetry.translation v).path (P.take n hn))) M R := by
  rcases exists_firstHit P M hM hfar with ⟨b, hb, a, s, hhit, hother, hinside⟩
  refine ⟨b + 1, Nat.succ_pos b, hb, -P.head.1, toEast a s, ?_, ?_⟩
  · apply ((rotation (toEast a s)).seedAnchored_iff _ _ _).mpr
    apply ((LatticeSymmetry.translation (-P.head.1)).seedAnchored_iff _ _ _).mpr
    exact hanch.take (b + 1) (Nat.succ_pos b)
  · set Q := P.take (b + 1) (Nat.succ_pos b) with hQ
    set p0 := P.head.1 with hp0
    set h := LatticeSymmetry.translation (-p0) with hh
    set g := rotation (toEast a s) with hg
    have hgshift : g.shift = 0 := d4_shift _
    have hpos : ∀ x : Position 2, h.pos x = fun j => x j - p0 j := by
      intro x
      rw [hh, translation_pos]
      funext j
      simp only [Position.translate_apply, Pi.neg_apply]
      ring
    have habs : ∀ (x : Position 2) (i : Fin 2), |g.pos (h.pos x) i| =
        |x (g.perm.symm i) - p0 (g.perm.symm i)| := by
      intro x i
      rw [g.abs_pos_apply hgshift, hpos]
    have hzero : ∀ x : Position 2, g.pos (h.pos x) 0 = s.coefficient * (x a - p0 a) := by
      intro x
      rw [hg, rotation_toEast_pos_zero, hpos]
    have hone : g.perm.symm 1 ≠ a := rotation_toEast_perm_symm_one a s
    have hlastQ : Q.last = P.nodes[b] := by
      have := TypedPath.take_last P (b + 1) (Nat.succ_pos b) hb
      simpa [hQ] using this
    have hlast : (g.path (h.path Q)).last = g.node (h.node (P.nodes[b])) := by
      rw [path_last, path_last, hlastQ]
    have hhead : (g.path (h.path Q)).head = g.node (h.node P.head) := by
      rw [path_head, path_head, hQ, TypedPath.take_head]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · show (g.path (h.path Q)).head.1 = 0
      rw [hhead]
      simp only [node_fst]
      have h0 : h.pos P.head.1 = 0 := by
        rw [hpos]
        funext j
        simp [hp0]
      rw [h0]
      exact g.pos_zero hgshift
    · show (g.path (h.path Q)).last.1 0 = M
      rw [hlast]
      simp only [node_fst]
      rw [hzero]
      exact hhit
    · show |(g.path (h.path Q)).last.1 1| < M
      rw [hlast]
      simp only [node_fst]
      rw [habs]
      exact hother _ hone
    · intro n hn hne i
      have hn' : n ∈ (g.path (h.path Q)).nodes := hn
      have hne' : n ≠ (g.path (h.path Q)).last := hne
      rw [hlast] at hne'
      rw [path_nodes, path_nodes, hQ, TypedPath.take_nodes] at hn'
      rcases List.mem_map.mp hn' with ⟨m₁, hm₁, rfl⟩
      rcases List.mem_map.mp hm₁ with ⟨m, hm, rfl⟩
      rcases List.mem_iff_getElem.mp hm with ⟨k, hk, rfl⟩
      rw [List.length_take] at hk
      rw [List.getElem_take] at hne'
      simp only [List.getElem_take, node_fst]
      have hkb : k < b := by
        by_contra hge
        have hkeq : k = b := by omega
        subst hkeq
        exact hne' rfl
      rw [habs]
      exact hinside k hkb _
    · intro q hq i
      have hq' : q ∈ (g.assembly (h.assembly S.seed)).support := hq
      rw [g.support_assembly, h.support_assembly] at hq'
      rcases hq' with ⟨q₁, ⟨q₀, hq₀, rfl⟩, rfl⟩
      rw [habs]
      exact hseed q₀ hq₀ _

/-- **SL4 (node 37 WLOG).**  To prove a property `Φ` of seed-anchored paths that is
invariant under translations and the four rotations (`hsymm` direction: from the image back
to the source) and lifts from prefixes, it suffices to prove it for paths in eastward
normal form `EastCanonical S' P' M R` in systems `S'` with the temperature, `|T|` and `|σ|`
of `S`.  Hypotheses on `P`: anchored at the seed, seed within radius `R` of `P₀`, some node
at distance at least `M > 0` from `P₀` (from extent `≥ 2M − 1`: `exists_far_of_extentAtLeast`).
Only rotations are used (no reflection), as in the paper. -/
theorem wlog_eastCanonical
    (Φ : (S : System 2 Label) → TypedPath 2 S.glue.interactionLaw → Prop)
    (htrans : ∀ (v : Position 2) (S : System 2 Label) (P : TypedPath 2 S.glue.interactionLaw),
      Φ ((LatticeSymmetry.translation v).system S) ((LatticeSymmetry.translation v).path P) →
        Φ S P)
    (hrot : ∀ (k : Fin 4) (S : System 2 Label) (P : TypedPath 2 S.glue.interactionLaw),
      Φ ((rotation k).system S) ((rotation k).path P) → Φ S P)
    (hprefix : ∀ (S : System 2 Label) (P : TypedPath 2 S.glue.interactionLaw) (n : ℕ)
      (hn : 0 < n), Φ S (P.take n hn) → Φ S P)
    (S : System 2 Label) (P : TypedPath 2 S.glue.interactionLaw)
    (parent : Node 2 (GluePort Label)) (hanch : SeedAnchored S parent P) (M R : ℤ)
    (hM : 0 < M) (hseed : ∀ q ∈ S.seed.support, ∀ i, |q i - P.head.1 i| ≤ R)
    (hfar : ∃ n ∈ P.nodes, ∃ i, M ≤ |n.1 i - P.head.1 i|)
    (hcanon : ∀ (S' : System 2 Label) (P' : TypedPath 2 S'.glue.interactionLaw)
      (parent' : Node 2 (GluePort Label)),
      S'.temperature = S.temperature → S'.tileSet.card = S.tileSet.card →
      S'.seed.support.ncard = S.seed.support.ncard →
      SeedAnchored S' parent' P' → EastCanonical S' P' M R → Φ S' P') :
    Φ S P := by
  rcases exists_eastCanonical S P parent hanch M R hM hseed hfar with
    ⟨n, hn, -, v, k, hanch', hcanon'⟩
  apply hprefix S P n hn
  apply htrans v
  apply hrot k
  refine hcanon ((rotation k).system ((LatticeSymmetry.translation v).system S)) _ _ rfl ?_ ?_
    hanch' hcanon'
  · rw [card_tileSet_system, card_tileSet_system]
  · rw [ncard_seed_system, ncard_seed_system]

/-- **SL4 (node 37, the instance used by Theorem 1.1).**  "Pumpable or fragile" satisfies
the hypotheses of `wlog_eastCanonical` other than `hcanon`: it suffices to prove it in
eastward normal form. -/
theorem pumpableOrFragile_of_eastCanonical (S : System 2 Label)
    (P : TypedPath 2 S.glue.interactionLaw) (parent : Node 2 (GluePort Label))
    (hanch : SeedAnchored S parent P) (M R : ℤ) (hM : 0 < M)
    (hseed : ∀ q ∈ S.seed.support, ∀ i, |q i - P.head.1 i| ≤ R)
    (hfar : ∃ n ∈ P.nodes, ∃ i, M ≤ |n.1 i - P.head.1 i|)
    (hcanon : ∀ (S' : System 2 Label) (P' : TypedPath 2 S'.glue.interactionLaw)
      (parent' : Node 2 (GluePort Label)),
      S'.temperature = S.temperature → S'.tileSet.card = S.tileSet.card →
      S'.seed.support.ncard = S.seed.support.ncard →
      SeedAnchored S' parent' P' → EastCanonical S' P' M R →
      Pumpable S' P' ∨ FragilePath S' P') :
    Pumpable S P ∨ FragilePath S P :=
  wlog_eastCanonical (fun S P => Pumpable S P ∨ FragilePath S P)
    (fun _ S P h => (pumpableOrFragile_transport_iff _ S P).mp h)
    (fun _ S P h => (pumpableOrFragile_transport_iff _ S P).mp h)
    (fun S P n hn h => h.elim (fun h => Or.inl (pumpable_of_prefix S P n hn h))
      (fun h => Or.inr (fragilePath_of_prefix S P n hn h)))
    S P parent hanch M R hM hseed hfar hcanon

namespace Example

open ATAM.Paths.Example

end Example

end MRW20

end Tile



end

-- source: Tile.MRW20.Main
section

namespace Tile

namespace MRW20

open Geometry ATAM ATAM.Paths ATAM.Paths.TypedWord ATAM.Transport2D

open ATAM.Transport2D.LatticeSymmetry

variable {Label : Type*} [DecidableEq Label]

theorem one_le_theorem46Bound (t s : ℕ) (ht : 1 ≤ t) : 1 ≤ theorem46Bound t s := by
  unfold theorem46Bound
  have hA : 1 ≤ (4 * t) ^ (4 * t + 1) := Nat.one_le_pow _ _ (by omega)
  calc 1 ≤ 1 * 1 := le_refl 1
    _ ≤ (4 * t) ^ (4 * t + 1) * (4 * s + 6) := Nat.mul_le_mul hA (by omega)

/-- **Row 37, constant arithmetic** (P8-2 Step 1).  With `K = (4t)^(4t+1)(4s+6)` and the
square radius `M = K + s`, the printed threshold satisfies `2M − 1 ≤ H` (indeed `2M ≤ H`):
`(8t)^(4t+1) = 2^(4t+1)(4t)^(4t+1) ≥ 2(4t)^(4t+1)` and `5s + 6 ≥ (4s + 6) + s`. -/
theorem two_mul_radius_le_theorem11Bound (t s : ℕ) (ht : 1 ≤ t) :
    2 * (theorem46Bound t s + s) ≤ theorem11Bound t s := by
  have hA : 0 < (4 * t) ^ (4 * t + 1) := pow_pos (by omega) _
  have h2 : 2 ≤ 2 ^ (4 * t + 1) :=
    calc 2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ (4 * t + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h8 : (8 * t) ^ (4 * t + 1) = 2 ^ (4 * t + 1) * (4 * t) ^ (4 * t + 1) := by
    rw [show 8 * t = 2 * (4 * t) by ring, mul_pow]
  have key : 2 * (theorem46Bound t s + s) ≤ theorem11Bound t s := by
    unfold theorem46Bound theorem11Bound
    rw [h8]
    have hs : s ≤ (4 * t) ^ (4 * t + 1) * s := Nat.le_mul_of_pos_left s hA
    calc 2 * ((4 * t) ^ (4 * t + 1) * (4 * s + 6) + s)
        ≤ 2 * ((4 * t) ^ (4 * t + 1) * (4 * s + 6) + (4 * t) ^ (4 * t + 1) * s) :=
          Nat.mul_le_mul_left 2 (Nat.add_le_add_left hs _)
      _ = 2 * (4 * t) ^ (4 * t + 1) * (5 * s + 6) := by ring
      _ ≤ 2 ^ (4 * t + 1) * (4 * t) ^ (4 * t + 1) * (5 * s + 6) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h2)
  exact key

/-- The same box-exit estimate also holds one unit below the printed bound.
The subtraction is in ℤ, as required by coordinate extent. -/
theorem theorem11Bound_ge_sub_one (t s : ℕ) (ht : 1 ≤ t) :
    2 * ((theorem46Bound t s : ℤ) + s) - 1 ≤ (theorem11Bound t s : ℤ) - 1 := by
  have hk : (2 * (theorem46Bound t s + s) : ℤ) ≤ theorem11Bound t s := by
    exact_mod_cast two_mul_radius_le_theorem11Bound t s ht
  linarith

/-- **SL11** (P8-2 Step 2).  Every seed tile lies within `|σ|` of `P₀` along each axis: the
seed is grid-connected (`IsAssembly`), so its coordinate span is at most `|σ| − 1`
(`coord_span_le`), and `P₀` is adjacent to the occupied parent seed tile. -/
theorem seed_near_head (S : System 2 Label) {parent : Node 2 (GluePort Label)}
    {P : TypedPath 2 S.glue.interactionLaw} (hanch : SeedAnchored S parent P) :
    ∀ q ∈ S.seed.support, ∀ i, |q i - P.head.1 i| ≤ (S.seed.support.ncard : ℤ) := by
  intro q hq i
  set V := S.seed_finite.toFinset with hV
  have hmem : ∀ x, x ∈ V ↔ x ∈ S.seed.support := fun x => Set.Finite.mem_toFinset _
  have hconn : Planar.UnitConnected V := by
    intro x hx y hy
    have h := S.seed_isAssembly.connected ((hmem x).mp hx) ((hmem y).mp hy)
    clear hx hy
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hab ih => exact ih.tail ⟨(hmem _).mpr hab.1, (hmem _).mpr hab.2.1, hab.2.2⟩
  have hpar : parent.1 ∈ S.seed.support := by
    have h := hanch.parent_occupied
    change S.seed parent.1 ≠ none
    change S.seed parent.1 = some parent.2 at h
    rw [h]
    exact Option.some_ne_none _
  have hcard : (V.card : ℤ) = S.seed.support.ncard := by
    rw [Set.ncard_eq_toFinset_card S.seed.support S.seed_finite]
  have h1 := Planar.coord_span_le V hconn i ((hmem _).mpr hpar) ((hmem _).mpr hq)
  have h2 := Planar.coord_span_le V hconn i ((hmem _).mpr hq) ((hmem _).mpr hpar)
  have h3 := PositiveRouteStep.coord_le hanch.parent_step i
  have h4 := PositiveRouteStep.le_coord hanch.parent_step i
  rw [hcard] at h1 h2
  rw [abs_le]
  constructor <;> linarith

/-- A producible path has at least one tile type in the inventory. -/
theorem one_le_card_of_producible {d : ℕ} (S : System d Label)
    {P : TypedPath d S.glue.interactionLaw} (hP : ProduciblePath S P) : 1 ≤ S.tileSet.card := by
  obtain ⟨parent, hanch⟩ := hP
  exact Finset.card_pos.mpr ⟨_, hanch.inventory _ P.head_mem⟩

/-- **Theorem 1.1, finite form** (mrw. 115–117, 2425–2453; node 37), from Theorem 4.6.  A
producible finite path of horizontal width or vertical height (coordinate extent, S16) at
least `(8|T|)^(4|T|+1)(5|σ|+6) - 1` in a temperature-one system is pumpable or fragile. -/
theorem theorem_1_1_finite_of_theorem46 (thm46 : Theorem46 Label) (S : System 2 Label)
    (htemperature : S.TemperatureOne) (P : TypedPath 2 S.glue.interactionLaw)
    (hP : ProduciblePath S P)
    (hlarge : ExtentAtLeast P.nodes 0 ((theorem11Bound S.tileSet.card S.seed.support.ncard : ℤ) - 1) ∨
      ExtentAtLeast P.nodes 1 ((theorem11Bound S.tileSet.card S.seed.support.ncard : ℤ) - 1)) :
    Pumpable S P ∨ FragilePath S P := by
  have ht := one_le_card_of_producible S hP
  obtain ⟨parent, hanch⟩ := hP
  have hconst := theorem11Bound_ge_sub_one S.tileSet.card S.seed.support.ncard ht
  have hK := one_le_theorem46Bound S.tileSet.card S.seed.support.ncard ht
  have hM : (0 : ℤ) < (theorem46Bound S.tileSet.card S.seed.support.ncard : ℤ) +
      S.seed.support.ncard := by
    have : (1 : ℤ) ≤ theorem46Bound S.tileSet.card S.seed.support.ncard := by exact_mod_cast hK
    have : (0 : ℤ) ≤ S.seed.support.ncard := Int.natCast_nonneg _
    linarith
  have hfar : ∃ n ∈ P.nodes, ∃ i, (theorem46Bound S.tileSet.card S.seed.support.ncard : ℤ) +
      S.seed.support.ncard ≤ |n.1 i - P.head.1 i| := by
    rcases hlarge with h | h
    · exact exists_far_of_extentAtLeast P 0 _ _ hconst h
    · exact exists_far_of_extentAtLeast P 1 _ _ hconst h
  refine pumpableOrFragile_of_eastCanonical S P parent hanch _ _ hM (seed_near_head S hanch)
    hfar ?_
  intro S' P' parent' htemp hcard hncard hanch' hcan
  refine thm46 S' P' (htemp.trans htemperature) ⟨parent', hanch'⟩
    (fun z hz hne => hcan.lt_last hz hne) ?_
  intro q hq
  have := hcan.seed_margin hq
  rw [hcard, hncard]
  linarith

/-- **SL5** (P8-2 Step 4 for rays): every finite prefix of a seed-anchored ray is a
seed-anchored (producible) path. -/
theorem rayAnchored_prefixPath {d : ℕ} {S : System d Label} {parent : Node d (GluePort Label)}
    {R : TypedRay d S.glue.interactionLaw} (h : RayAnchored S S.seedState parent R) (N : ℕ) :
    SeedAnchored S parent (R.prefixPath N) where
  parent_occupied := h.parent_occupied
  parent_step := by
    have : (R.prefixPath N).head = R.node 0 := by
      rw [TypedPath.head_eq_getElem]
      simp [TypedRay.prefixPath_nodes]
    rw [this]
    exact h.parent_step
  inventory := by
    intro n hn
    simp only [TypedRay.prefixPath_nodes, List.mem_map] at hn
    obtain ⟨k, -, rfl⟩ := hn
    exact h.inventory k
  vacant := by
    intro n hn
    simp only [TypedRay.prefixPath_nodes, List.mem_map] at hn
    obtain ⟨k, -, rfl⟩ := hn
    exact h.vacant k

/-- **Theorem 1.1, one-way-infinite form** (X2, P8-2 Steps 10–11), from Theorem 4.6.  A
seed-anchored typed ray whose horizontal or vertical extent (two finite witnesses) reaches
`(8|T|)^(4|T|+1)(5|σ|+6) - 1` is pumpable or fragile as a ray. -/
theorem theorem_1_1_omega_of_theorem46 (thm46 : Theorem46 Label) (S : System 2 Label)
    (htemperature : S.TemperatureOne) (R : TypedRay 2 S.glue.interactionLaw)
    (hR : ∃ parent, RayAnchored S S.seedState parent R)
    (hlarge : RayExtentAtLeast R 0 ((theorem11Bound S.tileSet.card S.seed.support.ncard : ℤ) - 1) ∨
      RayExtentAtLeast R 1 ((theorem11Bound S.tileSet.card S.seed.support.ncard : ℤ) - 1)) :
    RayPumpable S R ∨ FragileRay S R := by
  obtain ⟨parent, hanch⟩ := hR
  have lift : ∀ N, (Pumpable S (R.prefixPath N) ∨ FragilePath S (R.prefixPath N)) →
      RayPumpable S R ∨ FragileRay S R := by
    intro N h
    rcases h with h | ⟨β, hβ, hc⟩
    · exact Or.inl ⟨N, h⟩
    · exact Or.inr ⟨β, N, hβ, hc⟩
  rcases hlarge with h | h
  · obtain ⟨N, hN⟩ := h.prefixPath
    exact lift N (theorem_1_1_finite_of_theorem46 thm46 S htemperature (R.prefixPath N)
      ⟨parent, rayAnchored_prefixPath hanch N⟩ (Or.inl hN))
  · obtain ⟨N, hN⟩ := h.prefixPath
    exact lift N (theorem_1_1_finite_of_theorem46 thm46 S htemperature (R.prefixPath N)
      ⟨parent, rayAnchored_prefixPath hanch N⟩ (Or.inr hN))

namespace Example

end Example

end MRW20

end Tile



end

theorem solution.{u} {Label : Type u} [DecidableEq Label]
    (S : Tile.ATAM.System 2 Label) (htemperature : S.TemperatureOne)
    (R : Tile.ATAM.Paths.TypedRay 2 S.glue.interactionLaw)
    (hR : ∃ parent, Tile.ATAM.Paths.RayAnchored S S.seedState parent R)
    (hlarge :
      Tile.MRW20.RayExtentAtLeast R 0
          ((Tile.MRW20.theorem11Bound S.tileSet.card S.seed.support.ncard : ℤ) - 1) ∨
        Tile.MRW20.RayExtentAtLeast R 1
          ((Tile.MRW20.theorem11Bound S.tileSet.card S.seed.support.ncard : ℤ) - 1)) :
    Tile.MRW20.RayPumpable S R ∨ Tile.MRW20.FragileRay S R :=
  Tile.MRW20.theorem_1_1_omega_of_theorem46 MRW20.thm_4_6 S htemperature R hR hlarge
