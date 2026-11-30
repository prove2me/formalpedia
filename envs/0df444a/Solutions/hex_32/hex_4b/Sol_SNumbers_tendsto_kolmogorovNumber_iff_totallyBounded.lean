-- Prove2me | solution 1 for SNumbers.tendsto_kolmogorovNumber_iff_totallyBounded
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-25T05:52:12.043593+00:00
-- url     : https://prove2.me/submissions/88cf7426-37da-4f76-9c6f-627af65b9120

module
public import Definitions.hex_d8.hex_d0.Def_AddOns_Approximable
public import Definitions.hex_87.hex_55.Def_BasicResults_SVD
public import Definitions.hex_f4.hex_4f.Def_SNumbers_EntropyBounds
public import Definitions.hex_26.hex_db.Def_SNumbers_Uniqueness
public import Definitions.hex_4f.hex_d5.Def_AddOns_Compact
public import Theorems.hex_85.hex_91.Thm_SNumbers_tendsto_kolmogorovNumber_of_totallyBounded
public import Theorems.hex_89.hex_28.Thm_SNumbers_totallyBounded_of_tendsto_kolmogorovNumber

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
theorem _root_.solution (S : X →L[𝕜] Y) :
    Tendsto (kolmogorovNumber S) atTop (𝓝 0) ↔
      TotallyBounded (⇑S '' Metric.closedBall 0 1) :=
  ⟨totallyBounded_of_tendsto_kolmogorovNumber,
    tendsto_kolmogorovNumber_of_totallyBounded⟩
end SNumbers
