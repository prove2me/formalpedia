-- Prove2me | Definitions.hex_9b.hex_54.Def_ErdosSzemeredi_Corollaries_SumProduct_sums_v2
-- name    : ErdosSzemeredi_Corollaries_SumProduct_sums_v2
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:37:19.331596+00:00
-- url     : https://prove2.me/theorems/9b54ce1a-b550-5824-b96c-1feef2a7d982
-- title:
--   Set of $h$-fold sums
-- statement:
--   The set of all sums of $h$ elements of a finite set $A$.
-- source:
--   alpo.ge/statements_only, ErdosSzemeredi.lean:17

import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace ErdosSzemeredi
noncomputable section
namespace Corollaries.SumProduct
open Finset Module
open scoped Pointwise Classical

def sums {F : Type} [AddCommMonoid F] (h : ℕ) (A : Finset F) : Finset F :=
  (Fintype.piFinset fun _ : Fin h => A).image fun x => ∑ i, x i


