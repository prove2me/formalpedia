-- Prove2me | Definitions.hex_14.hex_9f.Def_Tile_ATAM_Transport2D
-- name    : Tile_ATAM_Transport2D
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-13T19:35:29.803932+00:00
-- url     : https://prove2.me/theorems/149f6a7d-f768-4ddb-ae62-add971451f38
-- title:
--   Tile.ATAM.Transport2D
-- statement:
--   Whole-system lattice transport (rotations, reflections, translations).
--
--   Definition layer of module `Tile.ATAM.Transport2D` from the Lean formalization of Meunier, Regnault and Woods, *The program-size complexity of self-assembled paths* (STOC 2020, arXiv:2002.04012), repository commit `6908db938`: the module's definitions, structures and instances, together with the lemmas those definitions depend on, copied verbatim. Project imports point at the sibling definition bundles; the remaining proofs of the module are in the theorem nodes of the MRW20 mission.
-- source:
--   https://github.com/xiangyazi24/tile/blob/6908db9385738a95b98fe98a5c1a4536b898e1aa/Tile/ATAM/Transport2D.lean

/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

import Definitions.hex_2f.hex_e3.Def_Tile_ATAM_Paths_Pump
import Definitions.hex_12.hex_81.Def_Tile_ATAM_Paths_Compatible
import Definitions.hex_5f.hex_e8.Def_Tile_Geometry_Planar_Visibility
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Data.Set.Card

namespace Tile

namespace ATAM

namespace Transport2D

open Geometry Paths

/-- The product of two signs: `twist positive s = s`, `twist negative s = s.opposite`. -/
def twist : AxisSign → AxisSign → AxisSign
  | .positive, s => s
  | .negative, s => s.opposite

@[simp]
theorem twist_twist (ε s : AxisSign) : twist ε (twist ε s) = s := by
  cases ε <;> cases s <;> rfl

@[simp]
theorem twist_opposite (ε s : AxisSign) : twist ε s.opposite = (twist ε s).opposite := by
  cases ε <;> cases s <;> rfl

theorem coefficient_twist (ε s : AxisSign) :
    (twist ε s).coefficient = ε.coefficient * s.coefficient := by
  cases ε <;> cases s <;> simp [twist, AxisSign.coefficient, AxisSign.opposite]

theorem coefficient_mul_self (s : AxisSign) : s.coefficient * s.coefficient = 1 := by
  cases s <;> simp [AxisSign.coefficient]

/-- **SL4.** An isometry of the lattice `ℤᵈ`: target coordinate `i` of the image of `p` is
`sign i · p (perm⁻¹ i) + shift i`.  With `shift = 0` and `d = 2` these are the eight
symmetries of the square (`d4`); `shift` alone gives the translations. -/
structure LatticeSymmetry (d : ℕ) where
  /-- Target coordinate `i` reads source coordinate `perm⁻¹ i`. -/
  perm : Equiv.Perm (Fin d)
  /-- Sign applied to target coordinate `i`. -/
  sign : Fin d → AxisSign
  /-- Translation applied after the signed permutation. -/
  shift : Position d

namespace LatticeSymmetry

variable {d : ℕ}

/-- The linear part (signed coordinate permutation) acting on displacement vectors. -/
def lin (g : LatticeSymmetry d) (v : Position d) : Position d :=
  fun i => (g.sign i).coefficient * v (g.perm.symm i)

/-- The action on lattice positions. -/
def pos (g : LatticeSymmetry d) (p : Position d) : Position d :=
  fun i => (g.sign i).coefficient * p (g.perm.symm i) + g.shift i

/-- The action on oriented directions: axis `a` goes to axis `perm a`, its sign is
multiplied by the sign of that target axis. -/
def dir (g : LatticeSymmetry d) (e : Direction d) : Direction d :=
  ⟨g.perm e.axis, twist (g.sign (g.perm e.axis)) e.sign⟩

/-- The inverse isometry. -/
def symm (g : LatticeSymmetry d) : LatticeSymmetry d where
  perm := g.perm.symm
  sign i := g.sign (g.perm i)
  shift i := -((g.sign (g.perm i)).coefficient * g.shift (g.perm i))

variable (g : LatticeSymmetry d)

@[simp]
theorem pos_apply (p : Position d) (i : Fin d) :
    g.pos p i = (g.sign i).coefficient * p (g.perm.symm i) + g.shift i := rfl

@[simp]
theorem lin_apply (v : Position d) (i : Fin d) :
    g.lin v i = (g.sign i).coefficient * v (g.perm.symm i) := rfl

@[simp] theorem symm_perm : g.symm.perm = g.perm.symm := rfl

@[simp] theorem symm_sign (i : Fin d) : g.symm.sign i = g.sign (g.perm i) := rfl

@[simp]
theorem symm_shift (i : Fin d) :
    g.symm.shift i = -((g.sign (g.perm i)).coefficient * g.shift (g.perm i)) := rfl

@[simp] theorem dir_axis (e : Direction d) : (g.dir e).axis = g.perm e.axis := rfl

@[simp]
theorem dir_sign (e : Direction d) :
    (g.dir e).sign = twist (g.sign (g.perm e.axis)) e.sign := rfl

/-- The inverse of the inverse is the symmetry itself. -/
@[simp]
theorem symm_symm : g.symm.symm = g := by
  obtain ⟨perm, sign, shift⟩ := g
  simp only [symm, mk.injEq]
  refine ⟨Equiv.symm_symm perm, ?_, ?_⟩
  · funext i
    simp only [Equiv.apply_symm_apply]
  · funext i
    simp only [Equiv.apply_symm_apply]
    linear_combination (shift i) * coefficient_mul_self (sign i)

/-- The inverse undoes the symmetry on positions. -/
@[simp]
theorem symm_pos_pos (p : Position d) : g.symm.pos (g.pos p) = p := by
  funext i
  simp only [pos_apply, symm_perm, symm_sign, symm_shift, Equiv.symm_symm,
    Equiv.symm_apply_apply]
  linear_combination (p i) * coefficient_mul_self (g.sign (g.perm i))

/-- The symmetry undoes its inverse on positions. -/
@[simp]
theorem pos_symm_pos (p : Position d) : g.pos (g.symm.pos p) = p := by
  funext i
  simp only [pos_apply, symm_perm, symm_sign, symm_shift, Equiv.symm_symm,
    Equiv.apply_symm_apply]
  linear_combination (p i - g.shift i) * coefficient_mul_self (g.sign i)

/-- The inverse undoes the symmetry on directions. -/
@[simp]
theorem symm_dir_dir (e : Direction d) : g.symm.dir (g.dir e) = e := by
  apply Direction.ext <;> simp [dir, symm]

/-- The symmetry undoes its inverse on directions. -/
@[simp]
theorem dir_symm_dir (e : Direction d) : g.dir (g.symm.dir e) = e := by
  apply Direction.ext <;> simp [dir, symm]

theorem pos_injective : Function.Injective g.pos := by
  intro p q h
  simpa using congrArg g.symm.pos h

theorem dir_injective : Function.Injective g.dir := by
  intro e f h
  simpa using congrArg g.symm.dir h

/-- The direction action as an equivalence; it reindexes sums over the `2d` faces. -/
def dirEquiv : Direction d ≃ Direction d where
  toFun := g.dir
  invFun := g.symm.dir
  left_inv := g.symm_dir_dir
  right_inv := g.dir_symm_dir

/-- Reversing a face commutes with the symmetry. -/
@[simp]
theorem dir_opposite (e : Direction d) : g.dir e.opposite = (g.dir e).opposite := by
  apply Direction.ext <;> simp [dir]

/-- The unit displacement of an image direction is the linear image of the source unit
displacement. -/
theorem dir_step (e : Direction d) : (g.dir e).step = g.lin e.step := by
  funext i
  by_cases h : i = g.perm e.axis
  · subst h
    simp [Direction.step, coefficient_twist]
  · have h' : g.perm.symm i ≠ e.axis := fun h' => h (by rw [← h']; simp)
    simp [Direction.step, h, h']

/-- The position action is affine with linear part `lin`. -/
theorem pos_translate (v p : Position d) :
    g.pos (Position.translate v p) = Position.translate (g.lin v) (g.pos p) := by
  funext i
  simp only [pos_apply, Position.translate_apply, lin_apply]
  ring

/-- A unit step is carried to the unit step of the image direction. -/
theorem pos_step (e : Direction d) (p : Position d) :
    g.pos (Position.translate e.step p) =
      Position.translate (g.dir e).step (g.pos p) := by
  rw [pos_translate, dir_step]

/-- Grid adjacency is exactly invariant. -/
theorem adjacent_pos_iff (p q : Position d) :
    Adjacent (g.pos p) (g.pos q) ↔ Adjacent p q := by
  have hfwd : ∀ (h : LatticeSymmetry d) (p q : Position d),
      Adjacent p q → Adjacent (h.pos p) (h.pos q) := by
    rintro h p q ⟨e, rfl⟩
    exact ⟨h.dir e, h.pos_step e p⟩
  refine ⟨fun hpq => ?_, hfwd g p q⟩
  simpa using hfwd g.symm _ _ hpq

variable {PortState : Type*}

/-- A tile type with its sides permuted: side `dir e` of the image shows side `e` of the
source (P8-2 Step 5: "label and strength on side Rd equal to those of c on side d"). -/
def tile (t : TileType d PortState) : TileType d PortState :=
  fun e => t (g.symm.dir e)

@[simp]
theorem tile_apply_dir (t : TileType d PortState) (e : Direction d) :
    g.tile t (g.dir e) = t e := by
  simp [tile]

@[simp]
theorem symm_tile_tile (t : TileType d PortState) : g.symm.tile (g.tile t) = t := by
  funext e
  simp [tile]

@[simp]
theorem tile_symm_tile (t : TileType d PortState) : g.tile (g.symm.tile t) = t := by
  funext e
  simp [tile]

theorem tile_injective : Function.Injective (g.tile (PortState := PortState)) := by
  intro t u h
  simpa using congrArg g.symm.tile h

/-- Permuting the sides of both tiles together with the face preserves bond strength. -/
theorem bondStrength_tile (law : Model.InteractionLaw PortState)
    (t u : TileType d PortState) (e : Direction d) :
    bondStrength law (g.tile t) (g.tile u) (g.dir e) = bondStrength law t u e := by
  unfold bondStrength
  rw [tile_apply_dir, ← dir_opposite, tile_apply_dir]

/-- The action on typed nodes. -/
def node (n : Node d PortState) : Node d PortState := (g.pos n.1, g.tile n.2)

@[simp] theorem node_fst (n : Node d PortState) : (g.node n).1 = g.pos n.1 := rfl

@[simp] theorem node_snd (n : Node d PortState) : (g.node n).2 = g.tile n.2 := rfl

/-- The action on raw assemblies: positions and tile sides together. -/
def assembly (α : RawAssembly d PortState) : RawAssembly d PortState :=
  fun p => (α (g.symm.pos p)).map g.tile

@[simp]
theorem assembly_apply_pos (α : RawAssembly d PortState) (p : Position d) :
    g.assembly α (g.pos p) = (α p).map g.tile := by
  simp [assembly]

@[simp]
theorem symm_assembly_assembly (α : RawAssembly d PortState) :
    g.symm.assembly (g.assembly α) = α := by
  funext p
  simp [assembly, Option.map_map, Function.comp_def]

@[simp]
theorem assembly_symm_assembly (α : RawAssembly d PortState) :
    g.assembly (g.symm.assembly α) = α := by
  funext p
  simp [assembly, Option.map_map, Function.comp_def]

/-- An image cell holds the image of a tile exactly when the source cell holds the tile. -/
theorem assembly_pos_eq_some_iff (α : RawAssembly d PortState) (p : Position d)
    (t : TileType d PortState) :
    g.assembly α (g.pos p) = some (g.tile t) ↔ α p = some t := by
  rw [assembly_apply_pos]
  constructor
  · intro h
    rcases Option.map_eq_some_iff.mp h with ⟨u, hu, hut⟩
    rw [hu, g.tile_injective hut]
  · intro h
    rw [h]
    rfl

/-- The action on oriented faces. -/
def face (f : Face d) : Face d := ⟨g.pos f.cell, g.dir f.direction⟩

@[simp] theorem face_cell (f : Face d) : (g.face f).cell = g.pos f.cell := rfl

@[simp]
theorem face_neighbor (f : Face d) : (g.face f).neighbor = g.pos f.neighbor := by
  simpa only [face, Face.neighbor] using (g.pos_step f.direction f.cell).symm

theorem face_injective : Function.Injective g.face := by
  intro f f' h
  have hc : g.pos f.cell = g.pos f'.cell := congrArg Face.cell h
  have hd : g.dir f.direction = g.dir f'.direction := congrArg Face.direction h
  exact Face.ext (g.pos_injective hc) (g.dir_injective hd)

theorem faceStrength_map (law : Model.InteractionLaw PortState)
    (α : RawAssembly d PortState) (f : Face d) :
    faceStrength law (g.assembly α) (g.face f) = faceStrength law α f := by
  unfold faceStrength
  rw [face_cell, face_neighbor, assembly_apply_pos, assembly_apply_pos]
  cases α f.cell with
  | none => rfl
  | some t =>
      cases α f.neighbor with
      | none => rfl
      | some u => exact g.bondStrength_tile law t u f.direction

theorem mem_support_iff (α : RawAssembly d PortState) (p : Position d) :
    g.pos p ∈ (g.assembly α).support ↔ p ∈ α.support := by
  change g.assembly α (g.pos p) ≠ none ↔ α p ≠ none
  rw [assembly_apply_pos]
  cases α p <;> simp

theorem support_assembly (α : RawAssembly d PortState) :
    (g.assembly α).support = g.pos '' α.support := by
  ext p
  constructor
  · intro hp
    refine ⟨g.symm.pos p, ?_, g.pos_symm_pos p⟩
    apply (g.mem_support_iff α (g.symm.pos p)).mp
    simpa using hp
  · rintro ⟨q, hq, rfl⟩
    exact (g.mem_support_iff α q).mpr hq

theorem finite_support_iff (α : RawAssembly d PortState) :
    (g.assembly α).support.Finite ↔ α.support.Finite := by
  rw [support_assembly]
  exact Set.finite_image_iff g.pos_injective.injOn

theorem isAssembly_map {α : RawAssembly d PortState} (hα : IsAssembly α) :
    IsAssembly (g.assembly α) := by
  constructor
  · rcases hα.nonempty with ⟨p, hp⟩
    exact ⟨g.pos p, (g.mem_support_iff α p).mpr hp⟩
  · intro x hx y hy
    have hx' : g.symm.pos x ∈ α.support := by
      apply (g.mem_support_iff α (g.symm.pos x)).mp
      simpa using hx
    have hy' : g.symm.pos y ∈ α.support := by
      apply (g.mem_support_iff α (g.symm.pos y)).mp
      simpa using hy
    have hpath := hα.connected hx' hy'
    have hlift : Relation.ReflTransGen (RestrictedEdge Adjacent (g.assembly α).support)
        (g.pos (g.symm.pos x)) (g.pos (g.symm.pos y)) := by
      apply hpath.lift g.pos
      intro a b edge
      exact ⟨(g.mem_support_iff α a).mpr edge.1, (g.mem_support_iff α b).mpr edge.2.1,
        (g.adjacent_pos_iff a b).mpr edge.2.2⟩
    simpa using hlift

theorem isAssembly_iff (α : RawAssembly d PortState) :
    IsAssembly (g.assembly α) ↔ IsAssembly α := by
  refine ⟨fun h => ?_, g.isAssembly_map⟩
  simpa using g.symm.isAssembly_map h

theorem stable_map (law : Model.InteractionLaw PortState) {temperature : ℕ}
    {α : RawAssembly d PortState} (hstable : Stable temperature law α) :
    Stable temperature law (g.assembly α) := by
  intro side hcut
  let sourceSide : Window d := fun p => side (g.pos p)
  have sourceCut : NontrivialCut α sourceSide := by
    rcases hcut with ⟨⟨a, ha, hfa⟩, ⟨b, hb, htb⟩⟩
    refine ⟨⟨g.symm.pos a, ?_, ?_⟩, ⟨g.symm.pos b, ?_, ?_⟩⟩
    · apply (g.mem_support_iff α (g.symm.pos a)).mp
      simpa using ha
    · simpa [sourceSide] using hfa
    · apply (g.mem_support_iff α (g.symm.pos b)).mp
      simpa using hb
    · simpa [sourceSide] using htb
  rcases hstable sourceSide sourceCut with ⟨faces, hfaces, hweight⟩
  refine ⟨faces.image g.face, ?_, ?_⟩
  · intro f hf
    rcases Finset.mem_image.mp hf with ⟨f₀, hf₀, rfl⟩
    rcases hfaces f₀ hf₀ with ⟨hfalse, htrue, hpositive⟩
    refine ⟨?_, ?_, ?_⟩
    · simpa [sourceSide] using hfalse
    · simpa [sourceSide] using htrue
    · unfold PositiveBond at hpositive ⊢
      rw [g.faceStrength_map]
      exact hpositive
  · calc
      temperature ≤ ∑ f ∈ faces, faceStrength law α f := hweight
      _ = ∑ f ∈ faces.image g.face, faceStrength law (g.assembly α) f := by
        rw [Finset.sum_image (fun f _ f' _ h => g.face_injective h)]
        exact Finset.sum_congr rfl (fun f _ => (g.faceStrength_map law α f).symm)

theorem stable_iff (temperature : ℕ) (law : Model.InteractionLaw PortState)
    (α : RawAssembly d PortState) :
    Stable temperature law (g.assembly α) ↔ Stable temperature law α := by
  refine ⟨fun h => ?_, g.stable_map law⟩
  simpa using g.symm.stable_map law h

/-- The tile action as an embedding, used to map finite inventories. -/
def tileEmbedding : TileType d PortState ↪ TileType d PortState :=
  ⟨g.tile, g.tile_injective⟩

/-- The image inventory: one image of each tile type (not a closure under the group). -/
def tileSet (T : Finset (TileType d PortState)) : Finset (TileType d PortState) :=
  T.map g.tileEmbedding

@[simp]
theorem tile_mem_tileSet_iff (T : Finset (TileType d PortState)) (t : TileType d PortState) :
    g.tile t ∈ g.tileSet T ↔ t ∈ T := by
  constructor
  · intro h
    rcases Finset.mem_map.mp h with ⟨u, hu, hut⟩
    rw [← g.tile_injective hut]
    exact hu
  · intro h
    exact Finset.mem_map.mpr ⟨t, h, rfl⟩

theorem usesOnly_map [DecidableEq PortState] {T : Finset (TileType d PortState)}
    {α : RawAssembly d PortState} (h : UsesOnly T α) :
    UsesOnly (g.tileSet T) (g.assembly α) := by
  intro p t ht
  unfold assembly at ht
  cases hs : α (g.symm.pos p) with
  | none => simp [hs] at ht
  | some u =>
      rw [hs] at ht
      cases ht
      exact (g.tile_mem_tileSet_iff T u).mpr (h _ u hs)

theorem usesOnly_iff [DecidableEq PortState] (T : Finset (TileType d PortState))
    (α : RawAssembly d PortState) :
    UsesOnly (g.tileSet T) (g.assembly α) ↔ UsesOnly T α := by
  refine ⟨fun h p t ht => ?_, g.usesOnly_map⟩
  have h' : g.assembly α (g.pos p) = some (g.tile t) := (g.assembly_pos_eq_some_iff α p t).mpr ht
  exact (g.tile_mem_tileSet_iff T t).mp (h _ _ h')

variable {Label : Type*} [DecidableEq Label]

/-- **SL4.** The image of a whole tile assembly system: the glue physics and the
temperature are unchanged; every tile type of the inventory and the seed (positions and
tile sides) are mapped.  Legality of the image seed is transported, not assumed. -/
def system (S : System d Label) : System d Label where
  glue := S.glue
  tileSet := g.tileSet S.tileSet
  seed := g.assembly S.seed
  temperature := S.temperature
  temperature_pos := S.temperature_pos
  seed_finite := (g.finite_support_iff S.seed).mpr S.seed_finite
  seed_isAssembly := g.isAssembly_map S.seed_isAssembly
  seed_usesOnly := g.usesOnly_map S.seed_usesOnly
  seed_stable := g.stable_map S.glue.interactionLaw S.seed_stable

@[simp] theorem system_glue (S : System d Label) : (g.system S).glue = S.glue := rfl

@[simp]
theorem system_tileSet (S : System d Label) : (g.system S).tileSet = g.tileSet S.tileSet :=
  rfl

@[simp] theorem system_seed (S : System d Label) : (g.system S).seed = g.assembly S.seed := rfl

@[simp]
theorem system_temperature (S : System d Label) :
    (g.system S).temperature = S.temperature := rfl

theorem temperatureOne_iff (S : System d Label) :
    (g.system S).TemperatureOne ↔ S.TemperatureOne := Iff.rfl

theorem isLegalAssembly_iff (S : System d Label) (α : RawAssembly d (GluePort Label)) :
    (g.system S).IsLegalAssembly (g.assembly α) ↔ S.IsLegalAssembly α := by
  simp only [System.IsLegalAssembly, system_tileSet, system_temperature, system_glue]
  rw [usesOnly_iff, isAssembly_iff, stable_iff]

/-- The image of a legal state. -/
def state (S : System d Label) (α : S.State) : (g.system S).State :=
  ⟨g.assembly α.1, (g.isLegalAssembly_iff S α.1).mpr α.2⟩

/-- The source state of a legal image state. -/
def unstate (S : System d Label) (β : (g.system S).State) : S.State :=
  ⟨g.symm.assembly β.1, by
    apply (g.isLegalAssembly_iff S (g.symm.assembly β.1)).mp
    simpa using β.2⟩

@[simp] theorem state_val (S : System d Label) (α : S.State) :
    (g.state S α).1 = g.assembly α.1 := rfl

@[simp] theorem unstate_val (S : System d Label) (β : (g.system S).State) :
    (g.unstate S β).1 = g.symm.assembly β.1 := rfl

@[simp]
theorem state_seedState (S : System d Label) : g.state S S.seedState = (g.system S).seedState :=
  rfl

/-- The image of one chronological placement. -/
def placement (S : System d Label) (z : S.Placement) : (g.system S).Placement :=
  ⟨g.pos z.position, g.tile z.tile⟩

/-- The source of one image placement. -/
def unplacement (S : System d Label) (z : (g.system S).Placement) : S.Placement :=
  ⟨g.symm.pos z.position, g.symm.tile z.tile⟩

section Paths

variable {law : Model.InteractionLaw PortState}

theorem positiveRouteStep_map {a b : Node d PortState} (h : PositiveRouteStep law a b) :
    PositiveRouteStep law (g.node a) (g.node b) := by
  rcases h with ⟨e, hpos, hstr⟩
  refine ⟨g.dir e, ?_, ?_⟩
  · simp only [node_fst]
    rw [← g.pos_step, hpos]
  · simpa [node, g.bondStrength_tile] using hstr

theorem positions_map (w : TypedWord d PortState) :
    TypedWord.positions (w.map g.node) = (TypedWord.positions w).map g.pos := by
  simp [TypedWord.positions, Function.comp_def]

/-- The image of a typed path: same order, every node mapped. -/
def path (P : TypedPath d law) : TypedPath d law where
  nodes := P.nodes.map g.node
  ne_nil := by simpa using P.ne_nil
  simple := by
    refine ⟨?_, ?_⟩
    · rw [positions_map]
      exact P.simple.1.map g.pos_injective
    · rw [List.isChain_map]
      exact P.simple.2.imp fun a b h => g.positiveRouteStep_map h

@[simp] theorem path_nodes (P : TypedPath d law) : (g.path P).nodes = P.nodes.map g.node :=
  rfl

/-- The image of a typed ray. -/
def ray (R : TypedRay d law) : TypedRay d law where
  node n := g.node (R.node n)
  injective := by
    intro m n h
    exact R.injective (g.pos_injective h)
  step n := g.positiveRouteStep_map (R.step n)

@[simp] theorem ray_node (R : TypedRay d law) (n : ℕ) : (g.ray R).node n = g.node (R.node n) :=
  rfl

end Paths

section Anchored

end Anchored

end LatticeSymmetry

namespace LatticeSymmetry

/-- Translation by `v` (identity permutation, positive signs). -/
def translation {d : ℕ} (v : Position d) : LatticeSymmetry d :=
  ⟨Equiv.refl _, fun _ => .positive, v⟩

/-- The eight elements of the dihedral group D4 acting on `ℤ²`, as `(k, m)`: first the
reflection `x ↦ −x` when `m`, then the counterclockwise rotation by `k · 90°`.
Rows `(perm, sign 0, sign 1)`: `(0,f) = id`, `(1,f) = (x,y) ↦ (−y,x)`,
`(2,f) = (x,y) ↦ (−x,−y)`, `(3,f) = (x,y) ↦ (y,−x)`, `(0,t) = (x,y) ↦ (−x,y)`,
`(1,t) = (x,y) ↦ (−y,−x)`, `(2,t) = (x,y) ↦ (x,−y)`, `(3,t) = (x,y) ↦ (y,x)`. -/
def d4 : Fin 4 × Bool → LatticeSymmetry 2
  | (0, false) => ⟨Equiv.refl _, ![.positive, .positive], 0⟩
  | (1, false) => ⟨Equiv.swap 0 1, ![.negative, .positive], 0⟩
  | (2, false) => ⟨Equiv.refl _, ![.negative, .negative], 0⟩
  | (3, false) => ⟨Equiv.swap 0 1, ![.positive, .negative], 0⟩
  | (0, true) => ⟨Equiv.refl _, ![.negative, .positive], 0⟩
  | (1, true) => ⟨Equiv.swap 0 1, ![.negative, .negative], 0⟩
  | (2, true) => ⟨Equiv.refl _, ![.positive, .negative], 0⟩
  | (3, true) => ⟨Equiv.swap 0 1, ![.positive, .positive], 0⟩

/-- The four rotations (counterclockwise by `k · 90°`). -/
def rotation (k : Fin 4) : LatticeSymmetry 2 := d4 (k, false)

/-- The two shift-free symmetries that send a vector to one with first coordinate
`± v a`: the rotation used in the proof of Theorem 1.1 sends the side first hit to the
east (P8-2 Step 5 table: east `id`, north `(x,y) ↦ (y,−x)`, west `(x,y) ↦ (−x,−y)`,
south `(x,y) ↦ (−y,x)`). -/
def toEast : Fin 2 → AxisSign → Fin 4
  | 0, .positive => 0
  | 0, .negative => 2
  | 1, .positive => 3
  | 1, .negative => 1

open Geometry.Planar

/-- Coordinates of a microgrid point. -/
def pointVec (x : Point) : Position 2 := ![x.1, x.2]

@[simp] theorem pointVec_zero (x : Point) : pointVec x 0 = x.1 := rfl

@[simp] theorem pointVec_one (x : Point) : pointVec x 1 = x.2 := rfl

@[simp]
theorem ofPosition_pointVec (x : Point) : Point.ofPosition (pointVec x) = x := rfl

/-- The same symmetry at microgrid scale four (translation part multiplied by four). -/
def scale4 (g : LatticeSymmetry 2) : LatticeSymmetry 2 :=
  ⟨g.perm, g.sign, fun i => 4 * g.shift i⟩

/-- The action on microgrid points. -/
def point (g : LatticeSymmetry 2) (x : Point) : Point :=
  Point.ofPosition (g.scale4.pos (pointVec x))

@[simp]
theorem point_fst (g : LatticeSymmetry 2) (x : Point) :
    (g.point x).1 = (g.sign 0).coefficient * pointVec x (g.perm.symm 0) + 4 * g.shift 0 := rfl

@[simp]
theorem point_snd (g : LatticeSymmetry 2) (x : Point) :
    (g.point x).2 = (g.sign 1).coefficient * pointVec x (g.perm.symm 1) + 4 * g.shift 1 := rfl

/-- `x` lies between `a` and `b` (the coordinate form of `OnSegment`). -/
def Between (a b x : ℤ) : Prop := (a ≤ x ∧ x ≤ b) ∨ (b ≤ x ∧ x ≤ a)

theorem onSegment_iff_between (a b x : Point) :
    OnSegment a b x ↔ Between a.1 b.1 x.1 ∧ Between a.2 b.2 x.2 := Iff.rfl

/-- The action on obstacle segments (both endpoints). -/
def segment {d : ℕ} (g : LatticeSymmetry d) (s : Position d × Position d) :
    Position d × Position d :=
  (g.pos s.1, g.pos s.2)

end LatticeSymmetry

namespace Example

open LatticeSymmetry

end Example

end Transport2D

end ATAM

end Tile


