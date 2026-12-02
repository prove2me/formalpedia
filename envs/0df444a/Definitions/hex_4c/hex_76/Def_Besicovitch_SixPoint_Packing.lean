-- Prove2me | Definitions.hex_4c.hex_76.Def_Besicovitch_SixPoint_Packing
-- name    : Besicovitch_SixPoint_Packing
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-02T10:50:33.159309+00:00
-- url     : https://prove2.me/theorems/4c762c5e-4efc-50c7-bd95-9c94fba40418
-- title:
--   Packing
-- statement:
--   Definitions and structural lemmas for Packing, from Yongxi Lin (CoolRmal/Besicovitchs-1-2; see pinned Apache-2.0 LICENSE)'s pinned Upper bound 0.6934 for the Besicovitch 1/2-problem in real Hilbert spaces development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/SixPoint/Packing.lean

module
public import Definitions.hex_a4.hex_b1.Def_Besicovitch_SixPoint_Configuration
public import Mathlib.Data.Finset.Lattice.Fold
set_option autoImplicit false
@[expose] public section
@[expose] public section
noncomputable section
open scoped BigOperators
namespace Besicovitch
variable {E : Type*} [PseudoMetricSpace E]
structure SixPointPacking (configuration : SixPointConfiguration E) where
  /-- The centers retained by the packing. -/
  support : Finset SixPointIndex
  meets_color : ∀ color, ∃ label, (color, label) ∈ support
  /-- The radius at each retained center. -/
  radius : support → Set.Icc (0 : ℝ) 1
  same_color_disjoint : ∀ i j : support, i ≠ j → i.1.1 = j.1.1 →
    (radius i : ℝ) + radius j ≤ dist (configuration i.1.1 i.1.2) (configuration j.1.1 j.1.2)
namespace SixPointPacking
variable {configuration : SixPointConfiguration E} (packing : SixPointPacking configuration)
theorem support_nonempty : packing.support.Nonempty := by
  obtain ⟨label, hlabel⟩ := packing.meets_color .red
  exact ⟨(.red, label), hlabel⟩
def totalRadius : ℝ :=
  packing.support.attach.sum fun i ↦ (packing.radius i : ℝ)
def virtualDiameter : ℝ :=
  packing.support.attach.sup' packing.support_nonempty.attach fun i ↦
    packing.support.attach.sup' packing.support_nonempty.attach fun j ↦
      dist (configuration i.1.1 i.1.2) (configuration j.1.1 j.1.2) +
        packing.radius i + packing.radius j
def score (s : ℝ) : ℝ :=
  packing.totalRadius - packing.virtualDiameter / (2 * s)
end SixPointPacking
end Besicovitch


