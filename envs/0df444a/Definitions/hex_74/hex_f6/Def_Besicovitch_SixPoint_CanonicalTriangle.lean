-- Prove2me | Definitions.hex_74.hex_f6.Def_Besicovitch_SixPoint_CanonicalTriangle
-- name    : Besicovitch_SixPoint_CanonicalTriangle
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-02T10:54:48.304404+00:00
-- url     : https://prove2.me/theorems/74f6b158-1e03-5f6a-aca2-cc2e890d4919
-- title:
--   Canonical Triangle
-- statement:
--   Definitions and structural lemmas for Canonical Triangle, from Yongxi Lin (CoolRmal/Besicovitchs-1-2; see pinned Apache-2.0 LICENSE)'s pinned Upper bound 0.6934 for the Besicovitch 1/2-problem in real Hilbert spaces development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/SixPoint/CanonicalTriangle.lean

module
public import Definitions.hex_a4.hex_b1.Def_Besicovitch_SixPoint_Configuration
set_option autoImplicit false
@[expose] public section
@[expose] public section
noncomputable section
namespace Besicovitch
variable {X : Type*} [PseudoMetricSpace X]
def canonicalTriangleRadius (root left right : X) : SixPointLabel → ℝ
  | .root => (dist root left + dist root right - dist left right) / 2
  | .left => (dist root left + dist left right - dist root right) / 2
  | .right => (dist root right + dist left right - dist root left) / 2
end Besicovitch


