-- Prove2me | solution 1 for Besicovitch.SixPointConfiguration.dist_redDisplacement
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T10:55:10.71977+00:00
-- url     : https://prove2.me/submissions/4c97dacb-fd19-43dc-bca5-f330baae202e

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
theorem _root_.solution (configuration : SixPointConfiguration E)
    (label₁ label₂ : SixPointLabel) :
    dist (configuration.redDisplacement label₁) (configuration.redDisplacement label₂) =
      dist (configuration .red label₁) (configuration .red label₂) := by
  simp [redDisplacement, dist_eq_norm]
end Besicovitch.SixPointConfiguration
