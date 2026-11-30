-- Prove2me | Definitions.hex_ee.hex_68.Def_Operator_Crouzeix_ApproximationSupNorm
-- name    : Operator_Crouzeix_ApproximationSupNorm
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-26T12:32:40.649038+00:00
-- url     : https://prove2.me/theorems/ee686507-85cf-49f7-ab12-6f7174b6e10e
-- title:
--   Approximation Sup Norm
-- statement:
--   Definitions and structural lemmas for Approximation Sup Norm, from Ezzeri Esa (savarin/lean-operator-theory; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Crouzeix-Palencia theorem, von Neumann inequality, and unitary power dilation development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/savarin/lean-operator-theory/blob/6f90bb7e6b056b54f56005e0416d77d6d7c2a478/Operator/Crouzeix/ApproximationSupNorm.lean

import Definitions.hex_90.hex_f9.Def_Operator_Crouzeix_SmoothApprox
import Definitions.hex_0d.hex_d6.Def_Operator_Crouzeix_VonNeumann
set_option autoImplicit false
open Filter Polynomial Set


