-- Prove2me | Definitions.hex_a4.hex_b1.Def_Besicovitch_SixPoint_Configuration
-- name    : Besicovitch_SixPoint_Configuration
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-02T10:50:02.702352+00:00
-- url     : https://prove2.me/theorems/a4b1a1e9-e630-52a0-a112-78abca0d1d85
-- title:
--   Configuration
-- statement:
--   Definitions and structural lemmas for Configuration, from Yongxi Lin (CoolRmal/Besicovitchs-1-2; see pinned Apache-2.0 LICENSE)'s pinned Upper bound 0.6934 for the Besicovitch 1/2-problem in real Hilbert spaces development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/SixPoint/Configuration.lean

module
public import Definitions.hex_da.hex_fa.Def_Besicovitch_Statement
set_option autoImplicit false
@[expose] public section
@[expose] public section
namespace Besicovitch
inductive SixPointColor
  | red
  | blue
  deriving DecidableEq
instance instFintypeSixPointColor : Fintype SixPointColor := ⟨{.red, .blue}, by rintro (_ | _) <;> decide⟩
inductive SixPointLabel
  | root
  | left
  | right
  deriving DecidableEq
instance instFintypeSixPointLabel : Fintype SixPointLabel := ⟨{.root, .left, .right}, by rintro (_ | _ | _) <;> decide⟩
abbrev SixPointIndex := SixPointColor × SixPointLabel
abbrev SixPointConfiguration (E : Type*) := SixPointColor → SixPointLabel → E
namespace SixPointConfiguration
variable {E : Type*}
def ofPoints (redRoot redLeft redRight blueRoot blueLeft blueRight : E) :
    SixPointConfiguration E
  | .red, .root => redRoot
  | .red, .left => redLeft
  | .red, .right => redRight
  | .blue, .root => blueRoot
  | .blue, .left => blueLeft
  | .blue, .right => blueRight
variable [PseudoMetricSpace E]
structure IsAdmissibleAt (configuration : SixPointConfiguration E) (s : ℝ) : Prop where
  root_distance : dist (configuration .red .root) (configuration .blue .root) = 1
  child_distance : ∀ color label, label ≠ .root →
    dist (configuration color .root) (configuration color label) ≤ 1
  sibling_distance : ∀ color,
    2 * s ≤ dist (configuration color .left) (configuration color .right)
end SixPointConfiguration
end Besicovitch


