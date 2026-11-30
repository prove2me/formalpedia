-- Prove2me | Definitions.hex_cd.hex_ca.Def_Dirichlet_Average_Bridge
-- name    : Dirichlet_Average_Bridge
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-28T10:46:32.942632+00:00
-- url     : https://prove2.me/theorems/cdca5224-a2d6-434b-bd26-be6f6f60eac7
-- title:
--   Bridge
-- statement:
--   Definitions and structural lemmas for Bridge, from Bastiaan J. Braams (bjbraams/lean-codes; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Carlson special functions via complex Dirichlet averages development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Average/Bridge.lean

module
public import Definitions.hex_32.hex_b7.Def_Dirichlet_Bridge
public import Definitions.hex_c7.hex_7b.Def_Dirichlet_Average_Real
public import Definitions.hex_22.hex_a6.Def_Dirichlet_Average_Basic
set_option autoImplicit true
@[expose] public section
open Complex MeasureTheory ProbabilityTheory
open scoped Classical
@[expose] public section
noncomputable section CarlsonDirichletBridge
namespace DirichletTransform
variable {ι : Type*} [Fintype ι]
end DirichletTransform
end CarlsonDirichletBridge


