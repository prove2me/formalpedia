-- Prove2me | solution 1 for Besicovitch.SixPointConfiguration.norm_rootDisplacement
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T10:56:43.802073+00:00
-- url     : https://prove2.me/submissions/e96ad927-83cb-414e-962f-7646d4940f2c

module
public import Definitions.hex_a4.hex_b1.Def_Besicovitch_SixPoint_Configuration
public import Definitions.hex_b0.hex_75.Def_Besicovitch_SixPoint_EndpointGeometry

set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open Besicovitch
variable {E : Type*} [NormedAddCommGroup E]
open Besicovitch.SixPointConfiguration
namespace Besicovitch.SixPointConfiguration
theorem _root_.solution {configuration : SixPointConfiguration E} {s : ℝ}
    (h : configuration.IsAdmissibleAt s) : ‖configuration.rootDisplacement‖ = 1 := by
  rw [rootDisplacement, norm_sub_rev]
  simpa [dist_eq_norm] using h.root_distance
end Besicovitch.SixPointConfiguration
