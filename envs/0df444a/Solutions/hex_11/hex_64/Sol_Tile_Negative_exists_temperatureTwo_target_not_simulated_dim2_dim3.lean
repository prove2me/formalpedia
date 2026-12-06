-- Prove2me | solution 1 for Tile.Negative.exists_temperatureTwo_target_not_simulated_dim2_dim3
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-22T01:55:42.947739+00:00
-- url     : https://prove2.me/submissions/88af652e-89d4-47ca-9814-eaeccd9af836

import Definitions.hex_2f.hex_61.Def_Tile_Negative_ThreeD_PathReplay
import Definitions.hex_4a.hex_f7.Def_Tile_Negative_ThreeD_DoubleWindow
import Definitions.hex_90.hex_b2.Def_Tile_Negative_ThreeD_ArmClassification
import Definitions.hex_7d.hex_05.Def_Tile_Negative_Universality2D
import Mathlib.Data.Nat.Basic
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.Notation.Pi.Basic
import Mathlib.Data.Fintype.OfMap
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Option.Basic
import Mathlib.Data.Set.Basic
import Mathlib.Data.Set.Insert
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Logic.Relation
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Set.Finite.Basic
import Theorems.hex_dd.hex_10.Thm_Tile_Negative_ThreeD_not_simulates_T18_of_temperatureOne_dim3
import Theorems.hex_31.hex_0f.Thm_Tile_Negative_not_simulates_T18_of_temperatureOne

set_option autoImplicit false
set_option relaxedAutoImplicit false

-- source: Tile.Negative.Universality3D
section

namespace Tile

namespace Negative

open ATAM

open Simulation

universe u v

/-- Theorem 1.6: the fixed planar T18 system has temperature two and resists
all temperature-one simulators in both dimensions, with arbitrary simulator
label universes, finite seeds, positive scales, and valid representations.
The 3D conclusion uses P4 simulator-grid face-neighbour fuzz, the conservative
cross-dimensional clean-mapping convention in ERRATA.md P4. -/
theorem exists_temperatureTwo_target_not_simulated_dim2_dim3_proof :
    ∃ target : System 2 Witness.T18.Glue,
      target = Witness.T18.system ∧ target.temperature = 2 ∧
      (∀ {Label : Type u} [DecidableEq Label]
        (S : System 2 Label) (scale : ℕ+)
        (R : Blocks.Representation 2 2 scale
          (TileType 2 (GluePort Label))
          (TileType 2 (GluePort Witness.T18.Glue))),
        S.TemperatureOne →
          ¬Simulates R (Blocks.SliceEmbedding.sameDimension 2) S target) ∧
      (∀ {Label : Type v} [DecidableEq Label]
        (S : System 3 Label) (scale : ℕ+)
        (R : Blocks.Representation 3 2 scale
          (TileType 3 (GluePort Label))
          (TileType 2 (GluePort Witness.T18.Glue))),
        S.TemperatureOne →
          ¬Simulates R Blocks.SliceEmbedding.plane2In3 S target) := by
  refine ⟨Witness.T18.system, rfl, Witness.T18.system_temperature, ?_, ?_⟩
  · intro Label _ S scale R htemperature
    exact not_simulates_T18_of_temperatureOne S scale R htemperature
  · intro Label _ S scale R htemperature
    exact ThreeD.not_simulates_T18_of_temperatureOne_dim3 S scale R htemperature

end Negative

end Tile



end

section
universe u v
open Tile in
open Tile.Negative in
open Tile.ATAM in
open Tile.Simulation in
theorem solution :
    ∃ target : System 2 Witness.T18.Glue,
      target = Witness.T18.system ∧ target.temperature = 2 ∧
      (∀ {Label : Type u} [DecidableEq Label]
        (S : System 2 Label) (scale : ℕ+)
        (R : Blocks.Representation 2 2 scale
          (TileType 2 (GluePort Label))
          (TileType 2 (GluePort Witness.T18.Glue))),
        S.TemperatureOne →
          ¬Simulates R (Blocks.SliceEmbedding.sameDimension 2) S target) ∧
      (∀ {Label : Type v} [DecidableEq Label]
        (S : System 3 Label) (scale : ℕ+)
        (R : Blocks.Representation 3 2 scale
          (TileType 3 (GluePort Label))
          (TileType 2 (GluePort Witness.T18.Glue))),
        S.TemperatureOne →
          ¬Simulates R Blocks.SliceEmbedding.plane2In3 S target) :=
  @Tile.Negative.exists_temperatureTwo_target_not_simulated_dim2_dim3_proof
end
