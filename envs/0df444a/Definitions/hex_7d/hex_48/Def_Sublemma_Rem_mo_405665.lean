-- Prove2me | Definitions.hex_7d.hex_48.Def_Sublemma_Rem_mo_405665
-- name    : Sublemma_Rem_mo_405665
-- status  : Definition
-- author  : @1-13rm0d
-- created : 2026-12-17T01:24:13.423767+00:00
-- url     : https://prove2.me/theorems/7d4804e5-a5a8-5f84-9d14-7dd1e9c24d92
-- title:
--   Helpers for mo:405665
-- statement:
--   Lean definitions for Künneth isomorphism for the internal Hom of complexes.
--
--   Source: https://mathoverflow.net/questions/405665
-- source:
--   https://mathoverflow.net/questions/405665

import Mathlib

set_option autoImplicit false

open CategoryTheory CochainComplex.HomComplex

namespace Problem

universe u

variable {k : Type u} [Field k]

/-- The internal Hom complex with its grading and scalar action. -/
noncomputable def linearHomComplex (X Y : CochainComplex (ModuleCat.{u} k) ℤ) :
    CochainComplex (ModuleCat.{u} k) ℤ where
  X n := ModuleCat.of k (Cochain X Y n)
  d i j := ModuleCat.ofHom (δ_hom k X Y i j)
  shape i j h := ModuleCat.hom_ext <| LinearMap.ext fun f => δ_shape i j h f
  d_comp_d' i j l _ _ := ModuleCat.hom_ext <| LinearMap.ext fun f => δ_δ i j l f

end Problem


