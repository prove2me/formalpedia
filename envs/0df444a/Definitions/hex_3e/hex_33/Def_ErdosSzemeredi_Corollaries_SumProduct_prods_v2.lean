-- Prove2me | Definitions.hex_3e.hex_33.Def_ErdosSzemeredi_Corollaries_SumProduct_prods_v2
-- name    : ErdosSzemeredi_Corollaries_SumProduct_prods_v2
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:37:20.167486+00:00
-- url     : https://prove2.me/theorems/3e33526c-4af0-517b-98ab-90ba6d554638
-- title:
--   Set of $h$-fold products
-- statement:
--   The set of all products of $h$ elements of a finite set $A$.
-- source:
--   alpo.ge/statements_only, ErdosSzemeredi.lean:20

import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace ErdosSzemeredi
noncomputable section
namespace Corollaries.SumProduct
open Finset Module
open scoped Pointwise Classical

def prods {F : Type} [CommMonoid F] (h : ℕ) (A : Finset F) : Finset F :=
  (Fintype.piFinset fun _ : Fin h => A).image fun x => ∏ i, x i


