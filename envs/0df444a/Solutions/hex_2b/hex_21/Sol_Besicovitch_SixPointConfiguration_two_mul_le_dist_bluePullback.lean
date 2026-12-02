-- Prove2me | solution 1 for Besicovitch.SixPointConfiguration.two_mul_le_dist_bluePullback
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T10:56:59.583229+00:00
-- url     : https://prove2.me/submissions/7cadffce-66e6-4f7f-b0f4-631db411a304

module
public import Definitions.hex_a4.hex_b1.Def_Besicovitch_SixPoint_Configuration
public import Definitions.hex_b0.hex_75.Def_Besicovitch_SixPoint_EndpointGeometry
public import Theorems.hex_cf.hex_43.Thm_Besicovitch_SixPointConfiguration_dist_bluePullback

set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open Besicovitch
variable {E : Type*} [NormedAddCommGroup E]
open Besicovitch.SixPointConfiguration
namespace Besicovitch.SixPointConfiguration
theorem _root_.solution {configuration : SixPointConfiguration E} {s : ℝ}
    (h : configuration.IsAdmissibleAt s) :
    2 * s ≤ dist (configuration.bluePullback .left)
      (configuration.bluePullback .right) := by
  rw [configuration.dist_bluePullback]
  exact h.sibling_distance .blue
end Besicovitch.SixPointConfiguration
