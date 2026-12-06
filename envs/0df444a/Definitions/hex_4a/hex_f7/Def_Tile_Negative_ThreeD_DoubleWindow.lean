-- Prove2me | Definitions.hex_4a.hex_f7.Def_Tile_Negative_ThreeD_DoubleWindow
-- name    : Tile_Negative_ThreeD_DoubleWindow
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-22T00:50:58.390241+00:00
-- url     : https://prove2.me/theorems/4af7dd8d-9cfc-4cf8-8a07-4ec60da511ce
-- title:
--   Tile.Negative.ThreeD.DoubleWindow
-- statement:
--   The three-dimensional double window: descriptors and the ledger tail.
--
--   Definition layer of module `Tile.Negative.ThreeD.DoubleWindow` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `142ce52f3`: the module's definitions, structures and instances needed by the paper-1 nodes, together with the lemmas those definitions depend on, copied verbatim. Project imports point at the sibling definition bundles; the remaining proofs of the module are in the theorem nodes of the paper-1 mission.
-- source:
--   https://github.com/xiangyazi24/tile/blob/142ce52f3a2588d01ba36c8917f5246fd6916bfe/Tile/Negative/ThreeD/DoubleWindow.lean

import Definitions.hex_be.hex_cc.Def_Tile_Negative_ThreeD_DoubleWindowClassify
import Definitions.hex_ac.hex_ec.Def_Tile_Negative_ThreeD_FiniteAlphabet

namespace Tile

namespace Negative

namespace ThreeD

open Witness.T18

namespace Figure4PrefixGeometry3

variable {PortState : Type*} {scale : ℕ+} {repeats : ℕ}
  {cut delta : ℤ} {law : Model.InteractionLaw PortState}
  {assembly : ATAM.RawAssembly 3 PortState} {shape : Shape}

/-- The exact first Figure-5 descriptor selected by the derived six-block
critical separator. -/
noncomputable def firstDescriptor3
    (context : Figure4PrefixGeometry3 scale repeats cut delta law assembly shape) :
    Geometry.Window.FiniteOverride 3 :=
  figure4WindowDescriptor3 scale cut ((repeats : ℤ) + 1) delta
    context.separator.color

/-- Away from all stored flips the first descriptor is the southeast slab at
the sampled cut.  The slab does not read the `z` coordinate. -/
theorem firstDescriptor3_base
    (context : Figure4PrefixGeometry3 scale repeats cut delta law assembly shape) :
    context.firstDescriptor3.base =
      southeastBase3 (Blocks.scaleInt scale * cut) 0 := by
  funext p
  simp [firstDescriptor3, figure4WindowDescriptor3,
    Geometry.Window.FiniteOverride.base,
    Geometry.Window.FiniteOverride.ofRelativePatch]

/-- The retained shore of the first descriptor is the `false` side. -/
@[simp]
theorem firstDescriptor3_complement
    (context : Figure4PrefixGeometry3 scale repeats cut delta law assembly shape) :
    context.firstDescriptor3.complement = false := rfl

/-- On the whole six-block critical region — all three shells of both macro
-columns — the first descriptor shows the separator colour. -/
theorem firstDescriptor3_atCritical
    (context : Figure4PrefixGeometry3 scale repeats cut delta law assembly shape)
    {p : Geometry.Position 3}
    (hp : InCriticalBox3 scale ((repeats : ℤ) + 1) p) :
    context.firstDescriptor3.toWindow p = context.separator.color p := by
  simpa [firstDescriptor3] using
    figure4WindowDescriptor3_at_criticalBox scale cut
      ((repeats : ℤ) + 1) delta context.separator.color hp

/-- First-window specialization of the uniform horizontal-slab ledger: every
positive bond crossing the rightward midline touches a stored flip. -/
theorem horizontal_patched3
    (context : Figure4PrefixGeometry3 scale repeats cut delta law assembly shape)
    (face : Geometry.Face 3) (hpositive : ATAM.PositiveBond law assembly face)
    (hhorizontal : OnSoutheastHorizontalRay3
      (Blocks.scaleInt scale * cut) 0 face) :
    context.firstDescriptor3.IsOverride face.cell ∨
      context.firstDescriptor3.IsOverride face.neighbor := by
  apply context.horizontal_patched_at3 cut context.firstDescriptor3
    context.cut_west context.firstDescriptor3_base
    context.firstDescriptor3_complement
    (fun {_p} hp => context.firstDescriptor3_atCritical hp)
    face hpositive hhorizontal

/-- Off macro-row zero the first descriptor is literally its southeast slab.
The hypothesis is a macro-ROW condition; the analogous macro-HEIGHT statement
is false, because the repaired patch deliberately spans `z ∈ {-1, 0, 1}`. -/
theorem firstDescriptor3_offRow
    (context : Figure4PrefixGeometry3 scale repeats cut delta law assembly shape)
    {p : Geometry.Position 3} (hrow : Blocks.blockIndex scale p 1 ≠ 0) :
    context.firstDescriptor3.toWindow p =
      southeastBase3 (Blocks.scaleInt scale * cut) 0 p := by
  simpa [firstDescriptor3] using
    figure4WindowDescriptor3_eq_base_of_blockRow_ne_zero scale cut
      ((repeats : ℤ) + 1) delta context.separator.color hrow

/-- No stored flip lies strictly west of the sampled cutting plane.  Both
towers sit at macro-columns at least `repeats + 1 - delta - 1 ≥ cut`, and the
bound is height-blind, so all six macroblocks of each tower are covered at
once. -/
theorem firstDescriptor3_notOverride_of_x_lt
    (context : Figure4PrefixGeometry3 scale repeats cut delta law assembly shape)
    {p : Geometry.Position 3}
    (hx : p 0 < Blocks.scaleInt scale * cut) :
    ¬context.firstDescriptor3.IsOverride p := by
  intro hoverride
  have hboxes := figure4WindowDescriptor3_override_boxes scale cut
    ((repeats : ℤ) + 1) delta context.separator.color
    (by simpa [firstDescriptor3] using hoverride)
  rcases hboxes with hwest | hcritical
  · have hlower := physical_x_lower_of_inCriticalBox3 scale
      ((repeats : ℤ) + 1 - delta) hwest
    have hcolumns : cut ≤ (repeats : ℤ) + 1 - delta - 1 := by
      have := context.cut_east
      omega
    have hphysical := (Int.mul_le_mul_of_nonneg_left hcolumns
      (Blocks.scaleInt_pos scale).le).trans hlower
    omega
  · have hlower := physical_x_lower_of_inCriticalBox3 scale
      ((repeats : ℤ) + 1) hcritical
    have hlower' : Blocks.scaleInt scale * (repeats : ℤ) ≤ p 0 := by
      simpa using hlower
    have hcolumns : cut ≤ (repeats : ℤ) := by
      have := context.cut_le_repeats_sub_two
      omega
    have hphysical := (Int.mul_le_mul_of_nonneg_left hcolumns
      (Blocks.scaleInt_pos scale).le).trans hlower'
    omega

/-- Strictly west of the sampled cutting plane the first window is on its
retained shore, at every macro-height. -/
theorem firstDescriptor3_eq_false_of_x_lt
    (context : Figure4PrefixGeometry3 scale repeats cut delta law assembly shape)
    {p : Geometry.Position 3}
    (hx : p 0 < Blocks.scaleInt scale * cut) :
    context.firstDescriptor3.toWindow p = false := by
  rw [context.firstDescriptor3.toWindow_outside
    (context.firstDescriptor3_notOverride_of_x_lt hx)]
  rw [context.firstDescriptor3_complement,
    congrFun context.firstDescriptor3_base p]
  simp [southeastBase3, not_le.mpr hx]

/-- The second Figure-5 descriptor: the exact scale-aligned translate of the
first, whose physical corner cut is therefore `cut + delta`. -/
noncomputable def secondDescriptor3
    (context : Figure4PrefixGeometry3 scale repeats cut delta law assembly shape) :
    Geometry.Window.FiniteOverride 3 :=
  context.firstDescriptor3.translate
    (Blocks.scaleVector scale ![delta, 0, 0])

/-- Translation does not change which shore is retained. -/
@[simp]
theorem secondDescriptor3_complement
    (context : Figure4PrefixGeometry3 scale repeats cut delta law assembly shape) :
    context.secondDescriptor3.complement = false := by
  simp [secondDescriptor3]

/-- The translated base is the southeast slab at the translated cut; the `y`
test and the free `z` axis are untouched by a purely horizontal shift. -/
theorem secondDescriptor3_base
    (context : Figure4PrefixGeometry3 scale repeats cut delta law assembly shape) :
    context.secondDescriptor3.base =
      southeastBase3 (Blocks.scaleInt scale * (cut + delta)) 0 := by
  funext p
  let shift := Blocks.scaleVector scale (![delta, 0, 0] : Geometry.Position 3)
  let q := Geometry.Position.translate (-shift) p
  have hp : p = Geometry.Position.translate shift q := by simp [q]
  calc
    context.secondDescriptor3.base p = context.firstDescriptor3.base q := by
      rw [hp]
      exact Geometry.Window.FiniteOverride.base_translate shift q
        context.firstDescriptor3
    _ = southeastBase3 (Blocks.scaleInt scale * cut) 0 q :=
      congrFun context.firstDescriptor3_base q
    _ = southeastBase3 (Blocks.scaleInt scale * (cut + delta)) 0 p := by
      rw [hp]
      exact southeastBase3_translate_scale scale cut delta q

/-- The shared middle tower carries exactly the separator colouring in the
second window as well as in the first, at all three shells.  The pull-back of
the real region under the shift is the west template of the first descriptor,
which is where the first descriptor stores the same colour. -/
theorem secondDescriptor3_atCritical
    (context : Figure4PrefixGeometry3 scale repeats cut delta law assembly shape)
    {p : Geometry.Position 3}
    (hp : InCriticalBox3 scale ((repeats : ℤ) + 1) p) :
    context.secondDescriptor3.toWindow p = context.separator.color p := by
  let shift := Blocks.scaleVector scale (![delta, 0, 0] : Geometry.Position 3)
  let q := Geometry.Position.translate (-shift) p
  have hpTranslated : p = Geometry.Position.translate shift q := by simp [q]
  have hq : InCriticalBox3 scale ((repeats : ℤ) + 1 - delta) q := by
    apply (inCriticalBox3_translate_scale_iff scale
      ((repeats : ℤ) + 1 - delta) delta q).mp
    rw [← hpTranslated]
    simpa using hp
  calc
    context.secondDescriptor3.toWindow p =
        context.firstDescriptor3.toWindow q := by
      rw [hpTranslated]
      exact Geometry.Window.FiniteOverride.toWindow_translate_apply
        shift q context.firstDescriptor3
    _ = context.separator.color
        (Geometry.Position.translate shift q) := by
      simpa [firstDescriptor3] using
        figure4WindowDescriptor3_at_westBox scale cut
          ((repeats : ℤ) + 1) delta context.separator.color
          (by have := context.gap; omega) hq
    _ = context.separator.color p := by rw [← hpTranslated]

/-- The translated descriptor stores flips only in the shared real tower and
in its east dummy copy; translating introduces no fourth tower. -/
theorem secondDescriptor3_override_boxes
    (context : Figure4PrefixGeometry3 scale repeats cut delta law assembly shape)
    {p : Geometry.Position 3}
    (hoverride : context.secondDescriptor3.IsOverride p) :
    InCriticalBox3 scale ((repeats : ℤ) + 1) p ∨
      InCriticalBox3 scale ((repeats : ℤ) + 1 + delta) p := by
  let shift := Blocks.scaleVector scale (![delta, 0, 0] : Geometry.Position 3)
  let q := Geometry.Position.translate (-shift) p
  have hp : p = Geometry.Position.translate shift q := by simp [q]
  have hqOverride : context.firstDescriptor3.IsOverride q := by
    apply (Geometry.Window.FiniteOverride.isOverride_translate shift q
      context.firstDescriptor3).mp
    rw [← hp]
    simpa [secondDescriptor3] using hoverride
  have hboxes := figure4WindowDescriptor3_override_boxes scale cut
    ((repeats : ℤ) + 1) delta context.separator.color
    (by simpa [firstDescriptor3] using hqOverride)
  rcases hboxes with hwest | heast
  · left
    rw [hp]
    simpa using (inCriticalBox3_translate_scale_iff scale
      ((repeats : ℤ) + 1 - delta) delta q).mpr hwest
  · right
    rw [hp]
    exact (inCriticalBox3_translate_scale_iff scale
      ((repeats : ℤ) + 1) delta q).mpr heast

/-- No stored flip of the translated descriptor lies west of the translated
cutting plane, at any macro-height. -/
theorem secondDescriptor3_notOverride_of_x_lt
    (context : Figure4PrefixGeometry3 scale repeats cut delta law assembly shape)
    {p : Geometry.Position 3}
    (hx : p 0 < Blocks.scaleInt scale * (cut + delta)) :
    ¬context.secondDescriptor3.IsOverride p := by
  intro hoverride
  rcases context.secondDescriptor3_override_boxes hoverride with
    hcritical | heast
  · have hlower := physical_x_lower_of_inCriticalBox3 scale
      ((repeats : ℤ) + 1) hcritical
    have hlower' : Blocks.scaleInt scale * (repeats : ℤ) ≤ p 0 := by
      simpa using hlower
    have hcolumns : cut + delta ≤ (repeats : ℤ) := by
      have := context.cut_east
      omega
    have hphysical := (Int.mul_le_mul_of_nonneg_left hcolumns
      (Blocks.scaleInt_pos scale).le).trans hlower'
    omega
  · have hlower := physical_x_lower_of_inCriticalBox3 scale
      ((repeats : ℤ) + 1 + delta) heast
    have hlower' : Blocks.scaleInt scale *
        ((repeats : ℤ) + delta) ≤ p 0 := by
      have heq : (repeats : ℤ) + 1 + delta - 1 =
          (repeats : ℤ) + delta := by ring
      rw [heq] at hlower
      exact hlower
    have hcolumns : cut + delta ≤ (repeats : ℤ) + delta := by
      have := context.cut_le_repeats_sub_two
      omega
    have hphysical := (Int.mul_le_mul_of_nonneg_left hcolumns
      (Blocks.scaleInt_pos scale).le).trans hlower'
    omega

/-- West of the translated cutting plane the second window is on its retained
shore. -/
theorem secondDescriptor3_eq_false_of_x_lt
    (context : Figure4PrefixGeometry3 scale repeats cut delta law assembly shape)
    {p : Geometry.Position 3}
    (hx : p 0 < Blocks.scaleInt scale * (cut + delta)) :
    context.secondDescriptor3.toWindow p = false := by
  rw [context.secondDescriptor3.toWindow_outside
    (context.secondDescriptor3_notOverride_of_x_lt hx)]
  rw [context.secondDescriptor3_complement,
    congrFun context.secondDescriptor3_base p]
  simp [southeastBase3, not_le.mpr hx]

/-- Horizontal-slab ledger clause for the translated descriptor. -/
theorem secondHorizontal_patched3
    (context : Figure4PrefixGeometry3 scale repeats cut delta law assembly shape)
    (face : Geometry.Face 3) (hpositive : ATAM.PositiveBond law assembly face)
    (hhorizontal : OnSoutheastHorizontalRay3
      (Blocks.scaleInt scale * (cut + delta)) 0 face) :
    context.secondDescriptor3.IsOverride face.cell ∨
      context.secondDescriptor3.IsOverride face.neighbor := by
  apply context.horizontal_patched_at3 (cut + delta)
    context.secondDescriptor3
    (by have := context.cut_west; have := context.gap; omega)
    context.secondDescriptor3_base context.secondDescriptor3_complement
    (fun {_p} hp => context.secondDescriptor3_atCritical hp)
    face hpositive hhorizontal

/-- Off macro-row zero the translated descriptor is its own southeast slab.
As for the first descriptor the hypothesis is a macro-ROW condition: the patch
spans all three macro-heights on purpose. -/
theorem secondDescriptor3_offRow
    (context : Figure4PrefixGeometry3 scale repeats cut delta law assembly shape)
    {p : Geometry.Position 3} (hrow : Blocks.blockIndex scale p 1 ≠ 0) :
    context.secondDescriptor3.toWindow p =
      southeastBase3 (Blocks.scaleInt scale * (cut + delta)) 0 p := by
  let shift := Blocks.scaleVector scale (![delta, 0, 0] : Geometry.Position 3)
  let q := Geometry.Position.translate (-shift) p
  have hp : p = Geometry.Position.translate shift q := by simp [q]
  have hindex := Blocks.blockIndex_translate_scale scale
    (![delta, 0, 0] : Geometry.Position 3) q
  have hrowEq : Blocks.blockIndex scale p 1 = Blocks.blockIndex scale q 1 := by
    rw [hp]
    have hcoordinate := congrFun hindex 1
    simpa [Geometry.Position.translate] using hcoordinate
  have hqRow : Blocks.blockIndex scale q 1 ≠ 0 := by
    intro hzero
    exact hrow (hrowEq.trans hzero)
  calc
    context.secondDescriptor3.toWindow p =
        context.firstDescriptor3.toWindow q := by
      rw [hp]
      exact Geometry.Window.FiniteOverride.toWindow_translate_apply
        shift q context.firstDescriptor3
    _ = southeastBase3 (Blocks.scaleInt scale * cut) 0 q :=
      context.firstDescriptor3_offRow hqRow
    _ = southeastBase3 (Blocks.scaleInt scale * (cut + delta)) 0 p := by
      rw [hp]
      exact southeastBase3_translate_scale scale cut delta q

/-- An occupied flip of the translated descriptor lies in the shared real
tower; the only other possible flip lies in the east dummy copy, which the
far-east envelope proves empty at every macro-height. -/
theorem criticalBox_of_secondOverride_of_occupied3
    (context : Figure4PrefixGeometry3 scale repeats cut delta law assembly shape)
    {p : Geometry.Position 3}
    (hoverride : context.secondDescriptor3.IsOverride p)
    (hoccupied : Blocks.OccupiedBlock scale assembly
      (Blocks.blockIndex scale p)) :
    InCriticalBox3 scale ((repeats : ℤ) + 1) p := by
  rcases context.secondDescriptor3_override_boxes hoverride with
    hcritical | heast
  · exact hcritical
  · exact (context.eastDummyBox_empty heast hoccupied).elim

/-- No positive bond crosses the finite critical-region detour of the first
window. -/
theorem firstOverride_compatible3
    (context : Figure4PrefixGeometry3 scale repeats cut delta law assembly shape)
    (face : Geometry.Face 3) (hpositive : ATAM.PositiveBond law assembly face)
    (hoverride : context.firstDescriptor3.IsOverride face.cell ∨
      context.firstDescriptor3.IsOverride face.neighbor) :
    context.firstDescriptor3.toWindow face.cell =
      context.firstDescriptor3.toWindow face.neighbor := by
  have hbonded : ATAM.Bonded law assembly face.cell face.neighbor :=
    ⟨face, rfl, rfl, hpositive⟩
  rcases hoverride with hcell | hneighbor
  · have hcritical := context.criticalBox_of_firstOverride_of_occupied3
      (by simpa [firstDescriptor3] using hcell)
      (occupiedBlock_cell_of_positiveBond3 scale hpositive)
    exact window_compatible_from_critical3 context cut context.firstDescriptor3
      context.cut_le_repeats_sub_two
      (fun {_p} hp => context.firstDescriptor3_atCritical hp)
      (fun {_p} hrow => context.firstDescriptor3_offRow hrow) hcritical hbonded
      (occupiedBlock_neighbor_of_positiveBond3 scale hpositive)
  · have hcritical := context.criticalBox_of_firstOverride_of_occupied3
      (by simpa [firstDescriptor3] using hneighbor)
      (occupiedBlock_neighbor_of_positiveBond3 scale hpositive)
    have hcompatible := window_compatible_from_critical3 context cut
      context.firstDescriptor3 context.cut_le_repeats_sub_two
      (fun {_p} hp => context.firstDescriptor3_atCritical hp)
      (fun {_p} hrow => context.firstDescriptor3_offRow hrow)
      hcritical hbonded.symm
      (occupiedBlock_cell_of_positiveBond3 scale hpositive)
    exact hcompatible.symm

/-- No positive bond crosses the translated finite detour either. -/
theorem secondOverride_compatible3
    (context : Figure4PrefixGeometry3 scale repeats cut delta law assembly shape)
    (face : Geometry.Face 3) (hpositive : ATAM.PositiveBond law assembly face)
    (hoverride : context.secondDescriptor3.IsOverride face.cell ∨
      context.secondDescriptor3.IsOverride face.neighbor) :
    context.secondDescriptor3.toWindow face.cell =
      context.secondDescriptor3.toWindow face.neighbor := by
  have hbonded : ATAM.Bonded law assembly face.cell face.neighbor :=
    ⟨face, rfl, rfl, hpositive⟩
  rcases hoverride with hcell | hneighbor
  · have hcritical := context.criticalBox_of_secondOverride_of_occupied3
      hcell (occupiedBlock_cell_of_positiveBond3 scale hpositive)
    exact window_compatible_from_critical3 context (cut + delta)
      context.secondDescriptor3 context.cut_east
      (fun {_p} hp => context.secondDescriptor3_atCritical hp)
      (fun {_p} hrow => context.secondDescriptor3_offRow hrow)
      hcritical hbonded
      (occupiedBlock_neighbor_of_positiveBond3 scale hpositive)
  · have hcritical := context.criticalBox_of_secondOverride_of_occupied3
      hneighbor (occupiedBlock_neighbor_of_positiveBond3 scale hpositive)
    have hcompatible := window_compatible_from_critical3 context (cut + delta)
      context.secondDescriptor3 context.cut_east
      (fun {_p} hp => context.secondDescriptor3_atCritical hp)
      (fun {_p} hrow => context.secondDescriptor3_offRow hrow)
      hcritical hbonded.symm
      (occupiedBlock_cell_of_positiveBond3 scale hpositive)
    exact hcompatible.symm

/-- A one-cell seed margin west of the first cut places the entire seed on the
retained shore of the first descriptor. -/
theorem seed_first3
    {Label : Type*} [DecidableEq Label] {S : ATAM.System 3 Label}
    {final : S.State}
    (context : Figure4PrefixGeometry3 scale repeats cut delta
      S.glue.interactionLaw final.1 shape)
    (hmargin : SupportWestWithNeighborMargin3 S.seed.support
      (Blocks.scaleInt scale * cut)) :
    S.seed.support ⊆ context.firstDescriptor3.toWindow.shore false := by
  intro p hp
  change context.firstDescriptor3.toWindow p = false
  apply context.firstDescriptor3_eq_false_of_x_lt
  have := hmargin hp
  omega

/-- The same first-cut margin also places the seed on the retained shore of
the translated descriptor, because the translation moves the cut east. -/
theorem seed_second3
    {Label : Type*} [DecidableEq Label] {S : ATAM.System 3 Label}
    {final : S.State}
    (context : Figure4PrefixGeometry3 scale repeats cut delta
      S.glue.interactionLaw final.1 shape)
    (hmargin : SupportWestWithNeighborMargin3 S.seed.support
      (Blocks.scaleInt scale * cut)) :
    S.seed.support ⊆ context.secondDescriptor3.toWindow.shore false := by
  have hcutOrder : Blocks.scaleInt scale * cut ≤
      Blocks.scaleInt scale * (cut + delta) := by
    rw [mul_add]
    have hdelta : 0 ≤ delta := by have := context.gap; omega
    have := Int.mul_nonneg (Blocks.scaleInt_pos scale).le hdelta
    omega
  have hsecondMargin := hmargin.mono hcutOrder
  intro p hp
  change context.secondDescriptor3.toWindow p = false
  apply context.secondDescriptor3_eq_false_of_x_lt
  have := hsecondMargin hp
  omega

/-- The seed owns no boundary bond of the first window. -/
theorem seedBondClear_first3
    {Label : Type*} [DecidableEq Label] {S : ATAM.System 3 Label}
    {final : S.State}
    (context : Figure4PrefixGeometry3 scale repeats cut delta
      S.glue.interactionLaw final.1 shape)
    (hmargin : SupportWestWithNeighborMargin3 S.seed.support
      (Blocks.scaleInt scale * cut)) :
    Movies.SeedBondClear S final context.firstDescriptor3.toWindow := by
  apply seedBondClear_of_supportWestWithNeighborMargin3 S final
    context.firstDescriptor3.toWindow (Blocks.scaleInt scale * cut) hmargin
  intro p hx
  exact context.firstDescriptor3_eq_false_of_x_lt hx

/-- The seed owns no boundary bond of the translated window either. -/
theorem seedBondClear_second3
    {Label : Type*} [DecidableEq Label] {S : ATAM.System 3 Label}
    {final : S.State}
    (context : Figure4PrefixGeometry3 scale repeats cut delta
      S.glue.interactionLaw final.1 shape)
    (hmargin : SupportWestWithNeighborMargin3 S.seed.support
      (Blocks.scaleInt scale * cut)) :
    Movies.SeedBondClear S final context.secondDescriptor3.toWindow := by
  have hcutOrder : Blocks.scaleInt scale * cut ≤
      Blocks.scaleInt scale * (cut + delta) := by
    rw [mul_add]
    have hdelta : 0 ≤ delta := by have := context.gap; omega
    have := Int.mul_nonneg (Blocks.scaleInt_pos scale).le hdelta
    omega
  apply seedBondClear_of_supportWestWithNeighborMargin3 S final
    context.secondDescriptor3.toWindow
    (Blocks.scaleInt scale * (cut + delta)) (hmargin.mono hcutOrder)
  intro p hx
  exact context.secondDescriptor3_eq_false_of_x_lt hx

/-- **The off-slice arm lane.**  An occupied macroblock at nonzero macro-height
whose macro-column lies strictly inside the sampled range sits on one of the
two arm lanes.

Nothing here assumes the shadow is empty; on the contrary, the lemma is a
statement about which shadows may be occupied.  The proof reads the shadow rule
of `ThreeD/Clean.lean` — the projection of an off-slice occupied block is
represented target support — and intersects it with the pre-flagpole
envelope. -/
theorem offSlice_blockRow_of_occupied3
    (context : Figure4PrefixGeometry3 scale repeats cut delta law assembly shape)
    {b : Geometry.Position 3}
    (hoccupied : Blocks.OccupiedBlock scale assembly b)
    (hoff : b 2 ≠ 0) (hwest : 2 ≤ b 0) (heast : b 0 ≤ (repeats : ℤ) - 1) :
    b 1 = 3 ∨ b 1 = -3 := by
  obtain ⟨q, hq, hx, hy, -⟩ :=
    occupiedBlock_offSlice_coords context.clean hoff hoccupied
  have henvelope := context.preFlagpole.support_subset_criticalEnvelope hq
  rcases henvelope with hseed | hstem | harm | hfinger
  · -- The seed cell is in macro-column `0`, west of the sampled range.
    exfalso
    have hq0 : q 0 = 0 := by rw [hseed]; simp
    omega
  · -- The seed stem is in macro-column `0` as well.
    exfalso
    omega
  · -- The two arm lanes: exactly the conclusion.
    rcases harm.2.2 with harmRow | harmRow
    · exact Or.inl (by omega)
    · exact Or.inr (by omega)
  · -- The finger column is one macro-column east of the sampled range.
    exfalso
    omega

/-- Cross membership for a positive bond on the vertical wall, given its macro
-column and the planar row bound.

Both the row bound and the height bound are inputs; the only new step is the
thin-off-slice one: a nonzero macro-height forces the macro-row onto an arm
lane, and below the corner the only arm lane is `-3`.  The five resulting
`(row, height)` pairs are exactly the five blocks of `InArmCross`. -/
theorem inArmCross_of_block_x3
    (context : Figure4PrefixGeometry3 scale repeats cut delta law assembly shape)
    {face : Geometry.Face 3} (hpositive : ATAM.PositiveBond law assembly face)
    (xBlock : ℤ) (hblockX : Blocks.blockIndex scale face.cell 0 = xBlock)
    (hxLower : 2 ≤ xBlock) (hxUpper : xBlock ≤ (repeats : ℤ) - 1)
    (hrowLower : -4 ≤ Blocks.blockIndex scale face.cell 1)
    (hrowUpper : Blocks.blockIndex scale face.cell 1 ≤ -2) :
    InArmCross (Blocks.blockIndex scale face.cell 1)
      (Blocks.blockIndex scale face.cell 2) := by
  have hoccupied : Blocks.OccupiedBlock scale assembly
      (Blocks.blockIndex scale face.cell) :=
    occupiedBlock_cell_of_positiveBond3 scale hpositive
  obtain ⟨hheightLower, hheightUpper⟩ :=
    occupiedBlock_height_bounds_of_mapsCleanly context.clean hoccupied
  by_cases hoff : Blocks.blockIndex scale face.cell 2 = 0
  · -- On the decoded slice: the three planar rows are the three on-slice
    -- blocks of the cross.
    rcases (by omega : Blocks.blockIndex scale face.cell 1 = -3 ∨
        Blocks.blockIndex scale face.cell 1 = -4 ∨
        Blocks.blockIndex scale face.cell 1 = -2) with hrow | hrow | hrow
    · exact Or.inl ⟨hrow, hoff⟩
    · exact Or.inr (Or.inl ⟨hrow, hoff⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨hrow, hoff⟩))
  · -- Off the slice: the arm lane is forced, and only two heights remain.
    have hlane := offSlice_blockRow_of_occupied3 context hoccupied hoff
      (by omega) (by omega)
    have hrow : Blocks.blockIndex scale face.cell 1 = -3 := by
      rcases hlane with hlane | hlane <;> omega
    rcases (by omega : Blocks.blockIndex scale face.cell 2 = -1 ∨
        Blocks.blockIndex scale face.cell 2 = 1) with hheight | hheight
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hrow, hheight⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hrow, hheight⟩)))

/-- Uniform cross clause of the three-dimensional southeast ledger: every
positive bond below the corner and across a sampled cutting plane lies on the
five-block transverse cross of that cut.

`OnSoutheastVerticalRay3` leaves the macro-height free, so the two orientations
of the crossing are still the only cases; the height is then supplied by the
assembly, never by a case split on the picture. -/
theorem vertical_cross_at3
    (context : Figure4PrefixGeometry3 scale repeats cut delta law assembly shape)
    (sampleCut : ℤ) (hsampleWest : 3 ≤ sampleCut)
    (hsampleEast : sampleCut ≤ (repeats : ℤ) - 2)
    (face : Geometry.Face 3) (hpositive : ATAM.PositiveBond law assembly face)
    (hvertical : OnSoutheastVerticalRay3
      (Blocks.scaleInt scale * sampleCut) 0 face) :
    InArmCross (Blocks.blockIndex scale face.cell 1)
      (Blocks.blockIndex scale face.cell 2) := by
  obtain ⟨hrowLower, hrowUpper⟩ := context.vertical_rows_at3 sampleCut
    hsampleWest hsampleEast face hpositive hvertical
  rcases hvertical with ⟨_hy, hpositiveDirection | hnegativeDirection⟩
  · rcases hpositiveDirection with ⟨_axis, _sign, hx⟩
    have hblockX : Blocks.blockIndex scale face.cell 0 = sampleCut - 1 := by
      change Int.ediv (face.cell 0) (Blocks.scaleInt scale) = sampleCut - 1
      rw [hx]
      exact scaleMul_sub_one_ediv scale sampleCut
    exact inArmCross_of_block_x3 context hpositive (sampleCut - 1) hblockX
      (by omega) (by omega) hrowLower hrowUpper
  · rcases hnegativeDirection with ⟨_axis, _sign, hx⟩
    have hblockX : Blocks.blockIndex scale face.cell 0 = sampleCut := by
      change Int.ediv (face.cell 0) (Blocks.scaleInt scale) = sampleCut
      rw [hx]
      exact Int.mul_ediv_cancel_left sampleCut (Blocks.scaleInt_ne_zero scale)
    exact inArmCross_of_block_x3 context hpositive sampleCut hblockX
      (by omega) (by omega) hrowLower hrowUpper

/-- First-cut specialization of the uniform cross clause. -/
theorem vertical_cross3
    (context : Figure4PrefixGeometry3 scale repeats cut delta law assembly shape)
    (face : Geometry.Face 3) (hpositive : ATAM.PositiveBond law assembly face)
    (hvertical : OnSoutheastVerticalRay3
      (Blocks.scaleInt scale * cut) 0 face) :
    InArmCross (Blocks.blockIndex scale face.cell 1)
      (Blocks.blockIndex scale face.cell 2) :=
  context.vertical_cross_at3 cut context.cut_west
    context.cut_le_repeats_sub_two face hpositive hvertical

/-- Translated-cut specialization of the uniform cross clause. -/
theorem secondVertical_cross3
    (context : Figure4PrefixGeometry3 scale repeats cut delta law assembly shape)
    (face : Geometry.Face 3) (hpositive : ATAM.PositiveBond law assembly face)
    (hvertical : OnSoutheastVerticalRay3
      (Blocks.scaleInt scale * (cut + delta)) 0 face) :
    InArmCross (Blocks.blockIndex scale face.cell 1)
      (Blocks.blockIndex scale face.cell 2) :=
  context.vertical_cross_at3 (cut + delta)
    (by have := context.cut_west; have := context.gap; omega)
    context.cut_east face hpositive hvertical

end Figure4PrefixGeometry3

/-- Finite geometric ledger for the unpatched three-dimensional southeast
boundary: vertical positive bonds lie on the transverse cross, and horizontal
positive bonds must touch a stored patch flip. -/
structure SoutheastBondLedger3 {PortState : Type*}
    (scale : ℕ+) (cut : ℤ) (law : Model.InteractionLaw PortState)
    (assembly : ATAM.RawAssembly 3 PortState)
    (descriptor : Geometry.Window.FiniteOverride 3) where
  vertical_cross : ∀ face, ATAM.PositiveBond law assembly face →
    OnSoutheastVerticalRay3 (Blocks.scaleInt scale * cut) 0 face →
      InArmCross (Blocks.blockIndex scale face.cell 1)
        (Blocks.blockIndex scale face.cell 2)
  horizontal_patched : ∀ face, ATAM.PositiveBond law assembly face →
    OnSoutheastHorizontalRay3 (Blocks.scaleInt scale * cut) 0 face →
      descriptor.IsOverride face.cell ∨
        descriptor.IsOverride face.neighbor

/-- The southeast ledger discharges the entire unpatched base boundary of a
three-dimensional finite-override window.

`southeastBase3_ne_neighbor` classifies a base-crossing face into the vertical
or the horizontal wall — the axis-2 branch of that classification is vacuous
because the slab is `z`-blind — and then the two ledger clauses place it in the
carrier or contradict the assumption that neither endpoint is a stored flip. -/
theorem boundaryBondsConfined_of_southeastLedger3
    {PortState : Type*} (scale : ℕ+) (cut : ℤ)
    (law : Model.InteractionLaw PortState)
    (assembly : ATAM.RawAssembly 3 PortState)
    (descriptor : Geometry.Window.FiniteOverride 3)
    (hbase : descriptor.base =
      southeastBase3 (Blocks.scaleInt scale * cut) 0)
    (ledger : SoutheastBondLedger3 scale cut law assembly descriptor)
    (hoverride : ∀ face, ATAM.PositiveBond law assembly face →
      (descriptor.IsOverride face.cell ∨
        descriptor.IsOverride face.neighbor) →
      descriptor.toWindow face.cell = descriptor.toWindow face.neighbor) :
    BoundaryBondsConfined law assembly descriptor.toWindow
      (flatArmFaces3 scale cut) := by
  apply boundaryBondsConfined_of_finiteOverride law assembly descriptor
    (flatArmFaces3 scale cut)
  · intro face hpositive hcell hneighbor hcross
    have hbaseCross : southeastBase3 (Blocks.scaleInt scale * cut) 0
        face.cell ≠ southeastBase3 (Blocks.scaleInt scale * cut) 0
          face.neighbor := by
      simpa [hbase] using hcross
    rcases southeastBase3_ne_neighbor
        (Blocks.scaleInt scale * cut) 0 face hbaseCross with
      hvertical | hhorizontal
    · apply (mem_flatArmFaces3_iff_coordinates scale cut face).mpr
      rcases hvertical with ⟨hynegative, hpositiveDirection | hnegativeDirection⟩
      · rcases hpositiveDirection with ⟨haxis, hsign, hx⟩
        refine ⟨haxis, ?_, ledger.vertical_cross face hpositive
          ⟨hynegative, Or.inl ⟨haxis, hsign, hx⟩⟩⟩
        rw [hsign]
        simpa [armSlotX] using hx
      · rcases hnegativeDirection with ⟨haxis, hsign, hx⟩
        refine ⟨haxis, ?_, ledger.vertical_cross face hpositive
          ⟨hynegative, Or.inr ⟨haxis, hsign, hx⟩⟩⟩
        rw [hsign]
        simpa [armSlotX] using hx
    · have htouchesCell : descriptor.IsOverride face.cell :=
        (ledger.horizontal_patched face hpositive hhorizontal).resolve_right
          hneighbor
      exact (hcell htouchesCell).elim
  · exact hoverride

namespace Figure4PrefixGeometry3

variable {PortState : Type*} {scale : ℕ+} {repeats : ℕ}
  {cut delta : ℤ} {law : Model.InteractionLaw PortState}
  {assembly : ATAM.RawAssembly 3 PortState} {shape : Shape}

/-- The Figure-5 eliminators fill both fields of the abstract southeast
boundary ledger at the first cut. -/
theorem firstLedger3
    (context : Figure4PrefixGeometry3 scale repeats cut delta law assembly shape) :
    SoutheastBondLedger3 scale cut law assembly context.firstDescriptor3 where
  vertical_cross := context.vertical_cross3
  horizontal_patched := context.horizontal_patched3

/-- Complete positive-bond confinement for the first finite-override window. -/
theorem firstBoundaryBondsConfined3
    (context : Figure4PrefixGeometry3 scale repeats cut delta law assembly shape) :
    BoundaryBondsConfined law assembly context.firstDescriptor3.toWindow
      (flatArmFaces3 scale cut) := by
  apply boundaryBondsConfined_of_southeastLedger3 scale cut law assembly
    context.firstDescriptor3 context.firstDescriptor3_base context.firstLedger3
  exact context.firstOverride_compatible3

/-- Translated-cut ledger, using the same derived six-block separator and the
exact translated finite descriptor. -/
theorem secondLedger3
    (context : Figure4PrefixGeometry3 scale repeats cut delta law assembly shape) :
    SoutheastBondLedger3 scale (cut + delta) law assembly
      context.secondDescriptor3 where
  vertical_cross := context.secondVertical_cross3
  horizontal_patched := context.secondHorizontal_patched3

/-- Complete positive-bond confinement for the translated second window. -/
theorem secondBoundaryBondsConfined3
    (context : Figure4PrefixGeometry3 scale repeats cut delta law assembly shape) :
    BoundaryBondsConfined law assembly context.secondDescriptor3.toWindow
      (flatArmFaces3 scale (cut + delta)) := by
  apply boundaryBondsConfined_of_southeastLedger3 scale (cut + delta) law
    assembly context.secondDescriptor3 context.secondDescriptor3_base
    context.secondLedger3
  exact context.secondOverride_compatible3

end Figure4PrefixGeometry3

/-- A complete three-dimensional two-window output.  The second window is
definitionally the scale-aligned translation of the first along the arm axis,
so exact global covariance is stored once rather than asserted as a separate
visual premise.  Both confinement fields name the five-block transverse
carrier of their own cut. -/
structure UniformDoubleWindow3
    {Label : Type*} [DecidableEq Label] (S : ATAM.System 3 Label)
    (scale : ℕ+) (cut delta : ℤ) (final : S.State) where
  descriptor : Geometry.Window.FiniteOverride 3
  seed_first : S.seed.support ⊆ descriptor.toWindow.shore false
  seed_second : S.seed.support ⊆
    (descriptor.translate
      (Blocks.scaleVector scale ![delta, 0, 0])).toWindow.shore false
  seedBond_first : Movies.SeedBondClear S final descriptor.toWindow
  seedBond_second : Movies.SeedBondClear S final
    (descriptor.translate
      (Blocks.scaleVector scale ![delta, 0, 0])).toWindow
  first_confined : BoundaryBondsConfined S.glue.interactionLaw final.1
    descriptor.toWindow (flatArmFaces3 scale cut)
  second_confined : BoundaryBondsConfined S.glue.interactionLaw final.1
    (descriptor.translate
      (Blocks.scaleVector scale ![delta, 0, 0])).toWindow
    (flatArmFaces3 scale (cut + delta))

namespace UniformDoubleWindow3

/-- The three-dimensional Figure-5 prefix geometry plus a finite-seed west
margin constructs the complete two-window certificate.  No window, separator, macro
-height, or emptiness of any shadow is assumed. -/
noncomputable def ofFigure4
    {Label : Type*} [DecidableEq Label] (S : ATAM.System 3 Label)
    (scale : ℕ+) (repeats : ℕ) (cut delta : ℤ) (final : S.State)
    (shape : Shape)
    (context : Figure4PrefixGeometry3 scale repeats cut delta
      S.glue.interactionLaw final.1 shape)
    (hseed : SupportWestWithNeighborMargin3 S.seed.support
      (Blocks.scaleInt scale * cut)) :
    UniformDoubleWindow3 S scale cut delta final where
  descriptor := context.firstDescriptor3
  seed_first := context.seed_first3 hseed
  seed_second := by
    simpa [Figure4PrefixGeometry3.secondDescriptor3] using
      context.seed_second3 hseed
  seedBond_first := context.seedBondClear_first3 hseed
  seedBond_second := by
    simpa [Figure4PrefixGeometry3.secondDescriptor3] using
      context.seedBondClear_second3 hseed
  first_confined := context.firstBoundaryBondsConfined3
  second_confined := by
    simpa [Figure4PrefixGeometry3.secondDescriptor3] using
      context.secondBoundaryBondsConfined3

end UniformDoubleWindow3

end ThreeD

end Negative

end Tile


