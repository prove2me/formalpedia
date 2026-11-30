-- Prove2me | solution 1 for SNumbers.isCompactOperator_of_tendsto_gelfandNumber
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-25T05:24:06.226794+00:00
-- url     : https://prove2.me/submissions/50dafcf4-7866-47f0-b448-99b3337917b6

module
public import Definitions.hex_d8.hex_d0.Def_AddOns_Approximable
public import Definitions.hex_87.hex_55.Def_BasicResults_SVD
public import Definitions.hex_f4.hex_4f.Def_SNumbers_EntropyBounds
public import Definitions.hex_26.hex_db.Def_SNumbers_Uniqueness
public import Definitions.hex_4f.hex_d5.Def_AddOns_Compact
public import Theorems.hex_99.hex_14.Thm_SNumbers_isCompactOperator_of_totallyBounded_image_closedBall
public import Theorems.hex_1b.hex_af.Thm_SNumbers_totallyBounded_of_tendsto_gelfandNumber

set_option autoImplicit true
@[expose] public section
public section
universe u
open Filter Topology
open scoped Cardinal
open SNumbers
variable {𝕜 : Type u} [RCLike 𝕜]
variable {X Y : Type u}
variable [NormedAddCommGroup X] [NormedSpace 𝕜 X]
variable [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
namespace SNumbers
theorem _root_.solution [CompleteSpace Y]
    {S : X →L[𝕜] Y} (hS : Tendsto (gelfandNumber S) atTop (𝓝 0)) :
    IsCompactOperator S :=
  isCompactOperator_of_totallyBounded_image_closedBall
    (totallyBounded_of_tendsto_gelfandNumber hS)
end SNumbers
