-- Prove2me | Definitions.hex_e2.hex_0d.Def_DomainRelationships_Defs
-- name    : DomainRelationships_Defs
-- status  : Definition
-- author  : @LG
-- created : 2026-12-16T18:25:50.800681+00:00
-- url     : https://prove2.me/theorems/e20dbf34-157d-5ad8-9812-4322642801f7
-- title:
--   Domain relationships: traceability and candidate characterization
-- statement:
--   Defines Traceable X Y Z (every open of X and of Y is the projection of some open of the subspace Z ⊆ X × Y), IsDomainRelationship X Y Z (X, Y, Z second-countable T0 plus traceability), and OpenSurjectiveProjections X Y Z (both projections Z → X, Z → Y are open surjections, the candidate characterization). Formalizes Assumptions of Physics problem #014.
-- source:
--   https://assumptionsofphysics.org/problems/014-DomainRelationships

import Mathlib

namespace DomainRelationships

open Set TopologicalSpace

/-- Traceability: every open set of X (and of Y) is the projection of some open set of the
joint domain Z ⊆ X × Y. Opens of Z are V ∩ Z for V open in the product. -/
def Traceable (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y] (Z : Set (X × Y)) : Prop :=
  (∀ U : Set X, IsOpen U → ∃ V : Set (X × Y), IsOpen V ∧ U = Prod.fst '' (V ∩ Z)) ∧
  (∀ U : Set Y, IsOpen U → ∃ V : Set (X × Y), IsOpen V ∧ U = Prod.snd '' (V ∩ Z))

/-- A domain relationship: X, Y and the subspace Z are second-countable T0, and Z is traceable. -/
def IsDomainRelationship (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y]
    (Z : Set (X × Y)) : Prop :=
  SecondCountableTopology X ∧ SecondCountableTopology Y ∧ T0Space X ∧ T0Space Y ∧
  SecondCountableTopology Z ∧ T0Space Z ∧ Traceable X Y Z

/-- The candidate characterization: both projections Z → X and Z → Y are open surjections. -/
def OpenSurjectiveProjections (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y]
    (Z : Set (X × Y)) : Prop :=
  IsOpenMap (fun z : Z => (z.val).1) ∧ IsOpenMap (fun z : Z => (z.val).2) ∧
  Function.Surjective (fun z : Z => (z.val).1) ∧ Function.Surjective (fun z : Z => (z.val).2)

end DomainRelationships


