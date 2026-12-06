-- Prove2me | Definitions.hex_be.hex_cc.Def_Tile_Negative_ThreeD_DoubleWindowClassify
-- name    : Tile_Negative_ThreeD_DoubleWindowClassify
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-22T00:48:25.930908+00:00
-- url     : https://prove2.me/theorems/becc72fb-d9b6-40f5-8bc0-99e48692fc98
-- title:
--   Tile.Negative.ThreeD.DoubleWindowClassify
-- statement:
--   Boundary classification for the three-dimensional double window.
--
--   Definition layer of module `Tile.Negative.ThreeD.DoubleWindowClassify` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `142ce52f3`: the module's definitions, structures and instances needed by the paper-1 nodes, together with the lemmas those definitions depend on, copied verbatim. Project imports point at the sibling definition bundles; the remaining proofs of the module are in the theorem nodes of the paper-1 mission.
-- source:
--   https://github.com/xiangyazi24/tile/blob/142ce52f3a2588d01ba36c8917f5246fd6916bfe/Tile/Negative/ThreeD/DoubleWindowClassify.lean

import Definitions.hex_fe.hex_ea.Def_Tile_Negative_ThreeD_DoubleWindowBase

namespace Tile

namespace Negative

namespace ThreeD

open Witness.T18

namespace Figure4PrefixGeometry3

variable {PortState : Type*} {scale : ℕ+} {repeats : ℕ}
  {cut delta : ℤ} {law : Model.InteractionLaw PortState}
  {assembly : ATAM.RawAssembly 3 PortState} {shape : Shape}

/-- An occupied endpoint stored by the first descriptor belongs to the real
six-block critical region, not to its empty west template.

Both towers of the descriptor carry all three shells, so this statement already
covers the `z = ±1` shadows: an override recorded over a shadow of the west
template is refuted by the moat, exactly like an override over its `z = 0`
block, because `westDummyBox_empty` never reads the macro-height. -/
theorem criticalBox_of_firstOverride_of_occupied3
    (context : Figure4PrefixGeometry3 scale repeats cut delta law assembly shape)
    {p : Geometry.Position 3}
    (hoverride : (figure4WindowDescriptor3 scale cut
      ((repeats : ℤ) + 1) delta context.separator.color).IsOverride p)
    (hoccupied : Blocks.OccupiedBlock scale assembly
      (Blocks.blockIndex scale p)) :
    InCriticalBox3 scale ((repeats : ℤ) + 1) p := by
  rcases figure4WindowDescriptor3_override_boxes scale cut ((repeats : ℤ) + 1)
      delta context.separator.color hoverride with hwest | hcritical
  · exact (context.westDummyBox_empty hwest hoccupied).elim
  · exact hcritical

/-- Once one endpoint lies in the six-block critical region, a positive-bond
neighbour is either still in the region or crosses its north/south macroblock
face.

There are **three** constructors, as in the plane.  The two horizontal escapes
are eliminated by the moat and the flagpole column, and the two *vertical*
escapes are eliminated by clean-map height confinement; neither family is
classified, so neither appears here.  The north/south displacement is written
as the macroblock step `![0, sign.coefficient, 0]` in order to agree
syntactically with `IsBoxPort3` (`ThreeD/Critical.lean`), so that a `north` or
`south` verdict can be handed straight to the derived separator with no glue
lemma in between. -/
inductive BoxNeighborKind3 (scale : ℕ+) (column : ℤ)
    (inside outside : Geometry.Position 3) : Prop where
  | internal : InCriticalBox3 scale column outside →
      BoxNeighborKind3 scale column inside outside
  | north : Blocks.blockIndex scale outside =
      Geometry.Position.translate
        ![0, Geometry.AxisSign.positive.coefficient, 0]
        (Blocks.blockIndex scale inside) →
      BoxNeighborKind3 scale column inside outside
  | south : Blocks.blockIndex scale outside =
      Geometry.Position.translate
        ![0, Geometry.AxisSign.negative.coefficient, 0]
        (Blocks.blockIndex scale inside) →
      BoxNeighborKind3 scale column inside outside

/-- Coordinatewise reading of a single macroblock step.

If the macroblock of `outside` is the macroblock `base` displaced by the unit
grid step along `axis` with sign `sign`, then each of its three coordinates is
`base` plus the sign coefficient on the stepped axis and `base` unchanged
elsewhere.  Factoring this out once is what keeps the twelve-branch
classification below from producing thirty-six separate component
obligations. -/
theorem blockIndex_step_coord3
    {outside base : Geometry.Position 3}
    {axis : Fin 3} {sign : Geometry.AxisSign}
    (hstep : Blocks.blockIndex scale outside =
      Geometry.Position.translate
        (Geometry.Direction.mk axis sign).step base)
    (i : Fin 3) :
    Blocks.blockIndex scale outside i =
      (if i = axis then sign.coefficient else 0) + base i := by
  rw [hstep]
  simp [Geometry.Position.translate, Geometry.Direction.step, Pi.single_apply]

/-- The three coordinates of a stepped macroblock, packaged for a base written
in the primitive normal form `![a, b, c]`.  This is the exact shape in which
`InCriticalBox3` hands a region cell to the classification below. -/
theorem blockIndex_step_coords3
    {outside : Geometry.Position 3} {a b c : ℤ}
    {axis : Fin 3} {sign : Geometry.AxisSign}
    (hstep : Blocks.blockIndex scale outside =
      Geometry.Position.translate
        (Geometry.Direction.mk axis sign).step ![a, b, c]) :
    Blocks.blockIndex scale outside 0 =
        (if (0 : Fin 3) = axis then sign.coefficient else 0) + a ∧
      Blocks.blockIndex scale outside 1 =
        (if (1 : Fin 3) = axis then sign.coefficient else 0) + b ∧
      Blocks.blockIndex scale outside 2 =
        (if (2 : Fin 3) = axis then sign.coefficient else 0) + c :=
  ⟨by simpa using blockIndex_step_coord3 hstep 0,
    by simpa using blockIndex_step_coord3 hstep 1,
    by simpa using blockIndex_step_coord3 hstep 2⟩

/-- **The twelve-branch escape ledger of the six-block critical region.**

A positive bond with one endpoint in the repaired region either stays in the
region, or crosses one of its north/south macroblock faces; nothing else is
possible.  The bond's macroblock displacement is one grid step along one of
three axes, from one of the two macro-columns, so there are twelve branches,
and they are discharged as follows.

*Horizontal (`x`) escapes.*  Stepping west out of the western macro-column
lands in the one-row-high central moat, which is empty at **every** macro
-height (`interiorMoat_empty`); stepping east out of the keystone column
lands in the flagpole column, whose occupancy at any of the three clean-legal
heights would already be the second half of the critical event
(`flagpole_empty`).  The two remaining horizontal steps move between the two
columns of the region and are internal.

*Transverse (`y`) escapes.*  These are the genuine ports.  The region has macro
-row `0` throughout, so a `±y` step lands in macro-row `±1`, and the
displacement is exactly the one used by `IsBoxPort3`.

*Vertical (`z`) escapes — new in three dimensions.*  A `±z` step keeps the macro
-column and the macro-row and moves the macro-height by one.  Each such
branch is split **once**, on whether the new height is still clean-legal:

* if it is, the neighbour is another shell of the same macro-column, so the
  step is internal — this is exactly what the six-block repair buys, and it is
  why no fourth constructor is needed;
* if it is not, the neighbour sits at macro-height `±2`, and
  `not_occupiedBlock_of_blockHeight_remote` contradicts the hypothesis that it
  is occupied.  The escape is *eliminated by cleanliness*, never assumed away.

No branch assumes the shadows are empty; the two keystone shadows may well be
occupied, and the classification is correct precisely because it treats them as
ordinary region cells. -/
theorem classify_criticalBox_neighbor3
    (context : Figure4PrefixGeometry3 scale repeats cut delta law assembly shape)
    {inside outside : Geometry.Position 3}
    (hinside : InCriticalBox3 scale ((repeats : ℤ) + 1) inside)
    (hbonded : ATAM.Bonded law assembly inside outside)
    (houtsideOccupied : Blocks.OccupiedBlock scale assembly
      (Blocks.blockIndex scale outside)) :
    BoxNeighborKind3 scale ((repeats : ℤ) + 1) inside outside := by
  have hcutWest := context.cut_west
  have hcutEast := context.cut_east
  have hgap := context.gap
  -- Name the macro-height of the region cell first, so that every later
  -- arithmetic side goal sees the bounds `-1 ≤ z ≤ 1`.
  obtain ⟨z, hzlo, hzhi, hcolumn⟩ := hinside
  rcases Blocks.blockIndex_eq_or_adjacent_of_adjacent scale
      hbonded.adjacent with hsame | ⟨⟨axis, sign⟩, hstep⟩
  · -- Both endpoints share a macroblock: the neighbour is in the same shell.
    refine .internal ⟨z, hzlo, hzhi, ?_⟩
    rcases hcolumn with hwest | heast
    · exact Or.inl (hsame.symm.trans hwest)
    · exact Or.inr (hsame.symm.trans heast)
  rcases hcolumn with hwest | heast
  · -- The region cell sits in the **western** macro-column `repeats`.
    rw [hwest] at hstep
    obtain ⟨h0, h1, h2⟩ := blockIndex_step_coords3 hstep
    fin_cases axis <;> cases sign <;>
      simp [Geometry.AxisSign.coefficient] at h0 h1 h2
    · -- `-x`: into the central moat, empty at every macro-height.
      exact absurd houtsideOccupied
        (context.interiorMoat_empty (by omega) (by omega) (by omega) (by omega))
    · -- `+x`: into the keystone macro-column of the same region.
      refine .internal ⟨z, hzlo, hzhi, Or.inr ?_⟩
      funext i
      fin_cases i <;> simp <;> omega
    · -- `-y`: a south port out of the western column.
      refine .south ?_
      rw [hwest]
      funext i
      fin_cases i <;>
        simp [Geometry.Position.translate, Geometry.AxisSign.coefficient] <;>
        omega
    · -- `+y`: a north port out of the western column.
      refine .north ?_
      rw [hwest]
      funext i
      fin_cases i <;>
        simp [Geometry.Position.translate, Geometry.AxisSign.coefficient] <;>
        omega
    · -- `-z`: down one shell, or off the bottom of the clean-legal range.
      by_cases hshell : 0 ≤ z
      · refine .internal ⟨z - 1, by omega, by omega, Or.inl ?_⟩
        funext i
        fin_cases i <;> simp <;> omega
      · exact absurd houtsideOccupied
          (not_occupiedBlock_of_blockHeight_remote context.clean
            (Or.inl (by omega)))
    · -- `+z`: up one shell, or off the top of the clean-legal range.
      by_cases hshell : z ≤ 0
      · refine .internal ⟨z + 1, by omega, by omega, Or.inl ?_⟩
        funext i
        fin_cases i <;> simp <;> omega
      · exact absurd houtsideOccupied
          (not_occupiedBlock_of_blockHeight_remote context.clean
            (Or.inr (by omega)))
  · -- The region cell sits in the **keystone** macro-column `repeats + 1`.
    rw [heast] at hstep
    obtain ⟨h0, h1, h2⟩ := blockIndex_step_coords3 hstep
    fin_cases axis <;> cases sign <;>
      simp [Geometry.AxisSign.coefficient] at h0 h1 h2
    · -- `-x`: back into the western macro-column of the same region.
      refine .internal ⟨z, hzlo, hzhi, Or.inl ?_⟩
      funext i
      fin_cases i <;> simp <;> omega
    · -- `+x`: into the flagpole macro-column, forbidden before the event.
      exact absurd houtsideOccupied
        (context.flagpole_empty (by omega) (by omega))
    · -- `-y`: a south port out of the keystone column.
      refine .south ?_
      rw [heast]
      funext i
      fin_cases i <;>
        simp [Geometry.Position.translate, Geometry.AxisSign.coefficient] <;>
        omega
    · -- `+y`: a north port out of the keystone column.
      refine .north ?_
      rw [heast]
      funext i
      fin_cases i <;>
        simp [Geometry.Position.translate, Geometry.AxisSign.coefficient] <;>
        omega
    · -- `-z`: down one shell of the keystone column, or off the range.
      by_cases hshell : 0 ≤ z
      · refine .internal ⟨z - 1, by omega, by omega, Or.inr ?_⟩
        funext i
        fin_cases i <;> simp <;> omega
      · exact absurd houtsideOccupied
          (not_occupiedBlock_of_blockHeight_remote context.clean
            (Or.inl (by omega)))
    · -- `+z`: up one shell of the keystone column, or off the range.
      by_cases hshell : z ≤ 0
      · refine .internal ⟨z + 1, by omega, by omega, Or.inr ?_⟩
        funext i
        fin_cases i <;> simp <;> omega
      · exact absurd houtsideOccupied
          (not_occupiedBlock_of_blockHeight_remote context.clean
            (Or.inr (by omega)))

/-- The window colouring is constant across every live bond out of the
six-block critical region.

This is the compatibility obligation of the Figure-5 splice, and it is where
the escape ledger is cashed in.  On an internal bond the derived separator is
edge-constant; on a north or south port the separator's forced value coincides
with the value the southeast slab already takes on the far side of the region.

The `z` axis contributes nothing new here, and that is a consequence of two
earlier design decisions rather than an accident: `southeastBase3` does not
read the macro-height, and the escape ledger has no vertical constructor.  The
port arithmetic therefore reduces to the macro-row, exactly as in the plane —
a north partner has macro-row `1`, hence physical `y ≥ 0`, so the slab is
`false` there, and a south partner has macro-row `-1`, hence physical `y < 0`
and macro-column at least `sampleCut`, so the slab is `true` there. -/
theorem window_compatible_from_critical3
    (context : Figure4PrefixGeometry3 scale repeats cut delta law assembly shape)
    (sampleCut : ℤ) (descriptor : Geometry.Window.FiniteOverride 3)
    (hsampleEast : sampleCut ≤ (repeats : ℤ) - 2)
    (hatCritical : ∀ ⦃p⦄,
      InCriticalBox3 scale ((repeats : ℤ) + 1) p →
        descriptor.toWindow p = context.separator.color p)
    (hoffRow : ∀ ⦃p⦄, Blocks.blockIndex scale p 1 ≠ 0 →
      descriptor.toWindow p =
        southeastBase3 (Blocks.scaleInt scale * sampleCut) 0 p)
    {inside outside : Geometry.Position 3}
    (hinside : InCriticalBox3 scale ((repeats : ℤ) + 1) inside)
    (hbonded : ATAM.Bonded law assembly inside outside)
    (houtsideOccupied : Blocks.OccupiedBlock scale assembly
      (Blocks.blockIndex scale outside)) :
    descriptor.toWindow inside = descriptor.toWindow outside := by
  have hinsideRow : Blocks.blockIndex scale inside 1 = 0 :=
    hinside.blockRow_eq_zero
  rcases classify_criticalBox_neighbor3 context hinside hbonded
      houtsideOccupied with hinterior | hnorth | hsouth
  · -- Internal bond, including every bond between two shells of the same
    -- macro-column: the separator is constant on region-restricted edges.
    rw [hatCritical hinside, hatCritical hinterior]
    exact context.separator.bond_constant ⟨hinside, hinterior, hbonded⟩
  · -- North port: the separator is forced `false`, and so is the slab, because
    -- the partner's macro-row `1` puts it physically at or above the midline.
    have hnorthPort : IsNorthPort3 scale ((repeats : ℤ) + 1) law
        assembly inside := ⟨hinside, outside, hbonded, hnorth⟩
    have houtsideY : Blocks.blockIndex scale outside 1 = 1 := by
      have hcoordinate := congrFun hnorth 1
      simp [Geometry.Position.translate,
        Geometry.AxisSign.coefficient] at hcoordinate
      omega
    have hyBounds := Blocks.coordinate_bounds_of_blockIndex_eq scale
      outside 1 1 houtsideY
    have hyNonnegative : 0 ≤ outside 1 := by
      have hscale := Blocks.scaleInt_pos scale
      omega
    rw [hatCritical hinside, context.separator.north hnorthPort,
      hoffRow (by omega)]
    simp [southeastBase3, hyNonnegative]
  · -- South port: the separator is forced `true`, and so is the slab, because
    -- the partner lies below the midline and no further west than the cut.
    have hsouthPort : IsSouthPort3 scale ((repeats : ℤ) + 1) law
        assembly inside := ⟨hinside, outside, hbonded, hsouth⟩
    have houtsideY : Blocks.blockIndex scale outside 1 = -1 := by
      have hcoordinate := congrFun hsouth 1
      simp [Geometry.Position.translate,
        Geometry.AxisSign.coefficient] at hcoordinate
      omega
    have houtsideX :
        Blocks.blockIndex scale outside 0 =
          Blocks.blockIndex scale inside 0 := by
      have hcoordinate := congrFun hsouth 0
      simpa [Geometry.Position.translate] using hcoordinate
    have hxBlockLower : sampleCut ≤ Blocks.blockIndex scale outside 0 := by
      obtain ⟨hinsideX, -, -, -⟩ :=
        (inCriticalBox3_iff_coords scale ((repeats : ℤ) + 1) inside).mp hinside
      omega
    have hxBounds := Blocks.coordinate_bounds_of_blockIndex_eq scale
      outside 0 (Blocks.blockIndex scale outside 0) rfl
    have hxPhysical : Blocks.scaleInt scale * sampleCut ≤ outside 0 :=
      (Int.mul_le_mul_of_nonneg_left hxBlockLower
        (Blocks.scaleInt_pos scale).le).trans hxBounds.1
    have hyBounds := Blocks.coordinate_bounds_of_blockIndex_eq scale
      outside 1 (-1) houtsideY
    have hyNegative : outside 1 < 0 := by
      simpa using hyBounds.2
    rw [hatCritical hinside, context.separator.south hsouthPort,
      hoffRow (by omega)]
    simp [southeastBase3, hxPhysical, hyNegative]

/-- Macro-row confinement of a positive bond below the corner, given its macro
-column.

The bottom arm of the target occupies macro-rows `-2` to `-4`; the moat above
it and the far south below it are empty.  In three dimensions the statement and
its proof are unchanged, because both eliminators used are height-free: the
macroblock of the bond's owner cell is deleted whatever its macro-height, so
the conclusion needs no `z` hypothesis and yields no `z` case. -/
theorem vertical_row_bounds_of_block_x3
    (context : Figure4PrefixGeometry3 scale repeats cut delta law assembly shape)
    {face : Geometry.Face 3} (hpositive : ATAM.PositiveBond law assembly face)
    (hy : face.cell 1 < 0) (xBlock : ℤ)
    (hblockX : Blocks.blockIndex scale face.cell 0 = xBlock)
    (hxLower : 2 ≤ xBlock) (hxUpper : xBlock ≤ (repeats : ℤ) - 1) :
    -4 ≤ Blocks.blockIndex scale face.cell 1 ∧
      Blocks.blockIndex scale face.cell 1 ≤ -2 := by
  -- A strictly negative physical `y` has a strictly negative macro-row.
  have hrowUpper : Blocks.blockIndex scale face.cell 1 ≤ -1 := by
    change Int.ediv (face.cell 1) (Blocks.scaleInt scale) ≤ -1
    rw [Int.ediv_of_neg_of_pos hy (Blocks.scaleInt_pos scale)]
    have hquotient : 0 ≤ (-face.cell 1 - 1) / Blocks.scaleInt scale :=
      Int.ediv_nonneg (by omega) (Blocks.scaleInt_pos scale).le
    omega
  have hoccupied : Blocks.OccupiedBlock scale assembly
      (Blocks.blockIndex scale face.cell) :=
    occupiedBlock_cell_of_positiveBond3 scale hpositive
  have hrowLower : -4 ≤ Blocks.blockIndex scale face.cell 1 := by
    by_contra hbad
    exact context.farSouth_empty (by omega) (by omega) hoccupied
  have hrowNotMinusOne : Blocks.blockIndex scale face.cell 1 ≠ -1 := by
    intro hrow
    exact context.interiorMoat_empty (by omega) (by omega) (by omega)
      (by omega) hoccupied
  exact ⟨hrowLower, by omega⟩

/-- E8 vertical-slab clause: a positive bond below the corner and across the
sampled cutting plane lies in one of the three permitted bottom-arm macroblock
rows.

`OnSoutheastVerticalRay3` leaves the macro-height completely free — it
constrains only coordinates `0` and `1` — so the planar case split on the two
orientations of the crossing is still exhaustive and no third case appears. -/
theorem vertical_rows_at3
    (context : Figure4PrefixGeometry3 scale repeats cut delta law assembly shape)
    (sampleCut : ℤ) (hsampleWest : 3 ≤ sampleCut)
    (hsampleEast : sampleCut ≤ (repeats : ℤ) - 2)
    (face : Geometry.Face 3) (hpositive : ATAM.PositiveBond law assembly face)
    (hvertical : OnSoutheastVerticalRay3
      (Blocks.scaleInt scale * sampleCut) 0 face) :
    -4 ≤ Blocks.blockIndex scale face.cell 1 ∧
      Blocks.blockIndex scale face.cell 1 ≤ -2 := by
  rcases hvertical with ⟨hy, hpositiveDirection | hnegativeDirection⟩
  · rcases hpositiveDirection with ⟨_axis, _sign, hx⟩
    have hblockX : Blocks.blockIndex scale face.cell 0 = sampleCut - 1 := by
      change Int.ediv (face.cell 0) (Blocks.scaleInt scale) = sampleCut - 1
      rw [hx]
      exact scaleMul_sub_one_ediv scale sampleCut
    exact vertical_row_bounds_of_block_x3 context hpositive hy (sampleCut - 1)
      hblockX (by omega) (by omega)
  · rcases hnegativeDirection with ⟨_axis, _sign, hx⟩
    have hblockX : Blocks.blockIndex scale face.cell 0 = sampleCut := by
      change Int.ediv (face.cell 0) (Blocks.scaleInt scale) = sampleCut
      rw [hx]
      exact Int.mul_ediv_cancel_left sampleCut (Blocks.scaleInt_ne_zero scale)
    exact vertical_row_bounds_of_block_x3 context hpositive hy sampleCut
      hblockX (by omega) (by omega)

/-- Assemble a macroblock address from its three coordinates.  Used to hand a
cell that has been described coordinatewise to the region predicates, which are
phrased in the primitive normal form `![x, y, z]`. -/
theorem blockIndex_eq_of_coords3 {p : Geometry.Position 3} {a b c : ℤ}
    (h0 : Blocks.blockIndex scale p 0 = a)
    (h1 : Blocks.blockIndex scale p 1 = b)
    (h2 : Blocks.blockIndex scale p 2 = c) :
    Blocks.blockIndex scale p = ![a, b, c] := by
  funext i
  fin_cases i
  · simpa using h0
  · simpa using h1
  · simpa using h2

/-- Every macroblock column that can carry a live bond across the midline east
of the cut is patched by the window.

**Why this statement carries the macro-height as a parameter.**  The planar
original is a four-step ladder on the macro-column: central moat, western
critical column, keystone column, flagpole-and-beyond.  A naive lift would
case-split on the macro-height as well and turn four branches into twelve.
That is unnecessary, because nothing in the ladder reads the height:
`southeastBase3` is `z`-blind, the region eliminators are `z`-blind, and
`InCriticalBox3` accepts any clean-legal height.  So the height is carried as a
single opaque parameter `z`, whose only job is to fix the shape of the two
macroblock addresses, and the ladder stays at four branches.

Note that `z` carries **no** hypothesis, not even `-1 ≤ z ≤ 1`.  Region
membership in the two middle branches is obtained from
`inCriticalBox3_of_occupied_of_blockRow_zero`, which reads the height off the
clean map given the occupancy that is already in hand; so the statement is true
for a formally arbitrary `z`, and the impossible heights are vacuous rather than
excluded by fiat.  The height is therefore never assumed to be `0`, and never
assumed to be legal either.

The two middle branches are where a live southbound bond out of one of the six
blocks is recognised as a south port, and they work verbatim for the `z = ±1`
shells — which is exactly the content of the repair, since a chain through a
keystone shadow is caught here rather than slipping past a `z = 0`-only
window. -/
theorem horizontal_inside_isOverride3
    (context : Figure4PrefixGeometry3 scale repeats cut delta law assembly shape)
    (sampleCut : ℤ) (descriptor : Geometry.Window.FiniteOverride 3)
    (hsampleWest : 3 ≤ sampleCut)
    (hbase : descriptor.base =
      southeastBase3 (Blocks.scaleInt scale * sampleCut) 0)
    (hcomplement : descriptor.complement = false)
    (hatCritical : ∀ ⦃p⦄,
      InCriticalBox3 scale ((repeats : ℤ) + 1) p →
        descriptor.toWindow p = context.separator.color p)
    (xBlock z : ℤ) (inside outside : Geometry.Position 3)
    (hxLower : sampleCut ≤ xBlock)
    (hinsideBlock : Blocks.blockIndex scale inside = ![xBlock, 0, z])
    (houtsideBlock : Blocks.blockIndex scale outside = ![xBlock, -1, z])
    (hinsideY : inside 1 = 0)
    (hbonded : ATAM.Bonded law assembly inside outside)
    (hoccupied : Blocks.OccupiedBlock scale assembly ![xBlock, 0, z]) :
    descriptor.IsOverride inside := by
  -- Coordinates of the two macroblocks in the indexed form `omega` needs.
  -- These look tautological but are load-bearing: to `omega` the projections
  -- `![xBlock, 0, z] i` and `Blocks.blockIndex scale inside i` are opaque
  -- atoms, and these three equations are what tie them back to `xBlock` and to
  -- the macro-row.  Deleting any one of them breaks the moat and column
  -- comparisons below (checked by deletion, one at a time).  No macro-height
  -- bound appears here: the height is supplied by cleanliness inside
  -- `inCriticalBox3_of_occupied_of_blockRow_zero`.
  have hcell0 : (![xBlock, 0, z] : Geometry.Position 3) 0 = xBlock := by simp
  have hcell1 : (![xBlock, 0, z] : Geometry.Position 3) 1 = 0 := by simp
  have hinside0 : Blocks.blockIndex scale inside 0 = xBlock := by
    rw [hinsideBlock]; simp
  have hinside1 : Blocks.blockIndex scale inside 1 = 0 := by
    rw [hinsideBlock]; simp
  have hinsideOccupied : Blocks.OccupiedBlock scale assembly
      (Blocks.blockIndex scale inside) := by
    rw [hinsideBlock]; exact hoccupied
  -- Step 1: nothing at all survives over the central moat.
  by_cases hmoat : xBlock ≤ (repeats : ℤ) - 1
  · exact absurd hoccupied
      (context.interiorMoat_empty (by omega) (by omega) (by omega) (by omega))
  -- Step 2: the western column of the six-block region.
  by_cases hwestBox : xBlock = (repeats : ℤ)
  · have hbox : InCriticalBox3 scale ((repeats : ℤ) + 1) inside :=
      inCriticalBox3_of_occupied_of_blockRow_zero context.clean hinsideOccupied
        (Or.inl (by omega)) hinside1
    have hsouth : IsSouthPort3 scale ((repeats : ℤ) + 1) law assembly
        inside := by
      refine ⟨hbox, outside, hbonded, ?_⟩
      rw [houtsideBlock, hinsideBlock]
      funext i
      fin_cases i <;>
        simp [Geometry.Position.translate, Geometry.AxisSign.coefficient]
    have hcolor : context.separator.color inside = true :=
      context.separator.south hsouth
    apply descriptor.isOverride_of_toWindow_ne_base hcomplement
    rw [hatCritical hbox, hcolor, congrFun hbase inside]
    simp [southeastBase3, hinsideY]
  -- Step 3: the keystone column of the six-block region.
  by_cases heastBox : xBlock = (repeats : ℤ) + 1
  · have hbox : InCriticalBox3 scale ((repeats : ℤ) + 1) inside :=
      inCriticalBox3_of_occupied_of_blockRow_zero context.clean hinsideOccupied
        (Or.inr (by omega)) hinside1
    have hsouth : IsSouthPort3 scale ((repeats : ℤ) + 1) law assembly
        inside := by
      refine ⟨hbox, outside, hbonded, ?_⟩
      rw [houtsideBlock, hinsideBlock]
      funext i
      fin_cases i <;>
        simp [Geometry.Position.translate, Geometry.AxisSign.coefficient]
    have hcolor : context.separator.color inside = true :=
      context.separator.south hsouth
    apply descriptor.isOverride_of_toWindow_ne_base hcomplement
    rw [hatCritical hbox, hcolor, congrFun hbase inside]
    simp [southeastBase3, hinsideY]
  -- Step 4: the flagpole column and everything east of it are empty.
  by_cases hflagpole : xBlock = (repeats : ℤ) + 2
  · exact absurd hoccupied (context.flagpole_empty (by omega) (by omega))
  · exact absurd hoccupied (context.farEast_empty (by omega))

/-- F2 horizontal-slab clause: every positive bond crossing the rightward
midline touches one of the flips implementing the six-block separator.

The macro-height is never a case split here.  It is not bounded in this
theorem at all: `horizontal_inside_isOverride3` takes the height as a plain
integer parameter, and the bound it eventually needs is produced inside
`inCriticalBox3_of_occupied_of_blockRow_zero`, which reads it off the
assembly's cleanliness rather than receiving it as a hypothesis.  The two
orientations of the crossing are the same two as in the plane, because a face
of the horizontal wall of a southeast slab is by definition a `±y` face. -/
theorem horizontal_patched_at3
    (context : Figure4PrefixGeometry3 scale repeats cut delta law assembly shape)
    (sampleCut : ℤ) (descriptor : Geometry.Window.FiniteOverride 3)
    (hsampleWest : 3 ≤ sampleCut)
    (hbase : descriptor.base =
      southeastBase3 (Blocks.scaleInt scale * sampleCut) 0)
    (hcomplement : descriptor.complement = false)
    (hatCritical : ∀ ⦃p⦄,
      InCriticalBox3 scale ((repeats : ℤ) + 1) p →
        descriptor.toWindow p = context.separator.color p)
    (face : Geometry.Face 3) (hpositive : ATAM.PositiveBond law assembly face)
    (hhorizontal : OnSoutheastHorizontalRay3
      (Blocks.scaleInt scale * sampleCut) 0 face) :
    descriptor.IsOverride face.cell ∨
      descriptor.IsOverride face.neighbor := by
  rcases hhorizontal with ⟨hxPhysical,
    hpositiveDirection | hnegativeDirection⟩
  · -- Northbound crossing: the owner cell is below the midline and the fresh
    -- endpoint is the region cell.
    rcases hpositiveDirection with ⟨haxis, hsign, hy⟩
    have hdirection : face.direction =
        (⟨1, .positive⟩ : Geometry.Direction 3) :=
      Geometry.Direction.ext haxis hsign
    have hneighborX : face.neighbor 0 = face.cell 0 := by
      simp [Geometry.Face.neighbor, hdirection, Geometry.Direction.step,
        Geometry.Position.translate]
    have hneighborY : face.neighbor 1 = 0 := by
      simp [Geometry.Face.neighbor, hdirection, Geometry.Direction.step,
        Geometry.Position.translate, Geometry.AxisSign.coefficient, hy]
    have hneighborZ : face.neighbor 2 = face.cell 2 := by
      simp [Geometry.Face.neighbor, hdirection, Geometry.Direction.step,
        Geometry.Position.translate]
    have hneighbor0 : Blocks.blockIndex scale face.neighbor 0 =
        Blocks.blockIndex scale face.cell 0 := by
      change Int.ediv (face.neighbor 0) (Blocks.scaleInt scale) =
        Int.ediv (face.cell 0) (Blocks.scaleInt scale)
      rw [hneighborX]
    have hneighbor1 : Blocks.blockIndex scale face.neighbor 1 = 0 := by
      change Int.ediv (face.neighbor 1) (Blocks.scaleInt scale) = 0
      rw [hneighborY]
      exact Int.zero_ediv _
    have hneighbor2 : Blocks.blockIndex scale face.neighbor 2 =
        Blocks.blockIndex scale face.cell 2 := by
      change Int.ediv (face.neighbor 2) (Blocks.scaleInt scale) =
        Int.ediv (face.cell 2) (Blocks.scaleInt scale)
      rw [hneighborZ]
    have hcell1 : Blocks.blockIndex scale face.cell 1 = -1 := by
      change Int.ediv (face.cell 1) (Blocks.scaleInt scale) = -1
      rw [hy]
      simpa using scaleMul_sub_one_ediv scale 0
    have hinsideBlock : Blocks.blockIndex scale face.neighbor =
        ![Blocks.blockIndex scale face.cell 0, 0,
          Blocks.blockIndex scale face.cell 2] :=
      blockIndex_eq_of_coords3 hneighbor0 hneighbor1 hneighbor2
    have houtsideBlock : Blocks.blockIndex scale face.cell =
        ![Blocks.blockIndex scale face.cell 0, -1,
          Blocks.blockIndex scale face.cell 2] :=
      blockIndex_eq_of_coords3 rfl hcell1 rfl
    have hoccupiedNeighbor : Blocks.OccupiedBlock scale assembly
        (Blocks.blockIndex scale face.neighbor) :=
      occupiedBlock_neighbor_of_positiveBond3 scale hpositive
    have hxLower : sampleCut ≤ Blocks.blockIndex scale face.cell 0 := by
      change sampleCut ≤ Int.ediv (face.cell 0) (Blocks.scaleInt scale)
      exact (Int.le_ediv_iff_mul_le (Blocks.scaleInt_pos scale)).mpr
        (by simpa [mul_comm] using hxPhysical)
    have hbonded : ATAM.Bonded law assembly face.neighbor face.cell :=
      (show ATAM.Bonded law assembly face.cell face.neighbor from
        ⟨face, rfl, rfl, hpositive⟩).symm
    right
    refine horizontal_inside_isOverride3 context sampleCut descriptor
      hsampleWest hbase hcomplement hatCritical
      (Blocks.blockIndex scale face.cell 0)
      (Blocks.blockIndex scale face.cell 2)
      face.neighbor face.cell hxLower hinsideBlock houtsideBlock hneighborY
      hbonded ?_
    rw [← hinsideBlock]
    exact hoccupiedNeighbor
  · -- Southbound crossing: the owner cell is the region cell and the fresh
    -- endpoint is below the midline.
    rcases hnegativeDirection with ⟨haxis, hsign, hy⟩
    have hdirection : face.direction =
        (⟨1, .negative⟩ : Geometry.Direction 3) :=
      Geometry.Direction.ext haxis hsign
    have hneighborX : face.neighbor 0 = face.cell 0 := by
      simp [Geometry.Face.neighbor, hdirection, Geometry.Direction.step,
        Geometry.Position.translate]
    have hneighborY : face.neighbor 1 = -1 := by
      simp [Geometry.Face.neighbor, hdirection, Geometry.Direction.step,
        Geometry.Position.translate, Geometry.AxisSign.coefficient, hy]
    have hneighborZ : face.neighbor 2 = face.cell 2 := by
      simp [Geometry.Face.neighbor, hdirection, Geometry.Direction.step,
        Geometry.Position.translate]
    have hcell1 : Blocks.blockIndex scale face.cell 1 = 0 := by
      change Int.ediv (face.cell 1) (Blocks.scaleInt scale) = 0
      rw [hy]
      exact Int.zero_ediv _
    have hneighbor0 : Blocks.blockIndex scale face.neighbor 0 =
        Blocks.blockIndex scale face.cell 0 := by
      change Int.ediv (face.neighbor 0) (Blocks.scaleInt scale) =
        Int.ediv (face.cell 0) (Blocks.scaleInt scale)
      rw [hneighborX]
    have hneighbor1 : Blocks.blockIndex scale face.neighbor 1 = -1 := by
      change Int.ediv (face.neighbor 1) (Blocks.scaleInt scale) = -1
      rw [hneighborY]
      simpa using scaleMul_sub_one_ediv scale 0
    have hneighbor2 : Blocks.blockIndex scale face.neighbor 2 =
        Blocks.blockIndex scale face.cell 2 := by
      change Int.ediv (face.neighbor 2) (Blocks.scaleInt scale) =
        Int.ediv (face.cell 2) (Blocks.scaleInt scale)
      rw [hneighborZ]
    have hinsideBlock : Blocks.blockIndex scale face.cell =
        ![Blocks.blockIndex scale face.cell 0, 0,
          Blocks.blockIndex scale face.cell 2] :=
      blockIndex_eq_of_coords3 rfl hcell1 rfl
    have houtsideBlock : Blocks.blockIndex scale face.neighbor =
        ![Blocks.blockIndex scale face.cell 0, -1,
          Blocks.blockIndex scale face.cell 2] :=
      blockIndex_eq_of_coords3 hneighbor0 hneighbor1 hneighbor2
    have hoccupiedCell : Blocks.OccupiedBlock scale assembly
        (Blocks.blockIndex scale face.cell) :=
      occupiedBlock_cell_of_positiveBond3 scale hpositive
    have hxLower : sampleCut ≤ Blocks.blockIndex scale face.cell 0 := by
      change sampleCut ≤ Int.ediv (face.cell 0) (Blocks.scaleInt scale)
      exact (Int.le_ediv_iff_mul_le (Blocks.scaleInt_pos scale)).mpr
        (by simpa [mul_comm] using hxPhysical)
    have hbonded : ATAM.Bonded law assembly face.cell face.neighbor :=
      ⟨face, rfl, rfl, hpositive⟩
    left
    refine horizontal_inside_isOverride3 context sampleCut descriptor
      hsampleWest hbase hcomplement hatCritical
      (Blocks.blockIndex scale face.cell 0)
      (Blocks.blockIndex scale face.cell 2)
      face.cell face.neighbor hxLower hinsideBlock houtsideBlock hy
      hbonded ?_
    rw [← hinsideBlock]
    exact hoccupiedCell

end Figure4PrefixGeometry3

end ThreeD

end Negative

end Tile


