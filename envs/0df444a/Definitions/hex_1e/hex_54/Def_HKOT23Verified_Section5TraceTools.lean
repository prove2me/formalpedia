-- Prove2me | Definitions.hex_1e.hex_54.Def_HKOT23Verified_Section5TraceTools
-- name    : HKOT23Verified_Section5TraceTools
-- status  : Definition
-- author  : @stockfish-soup
-- created : 2026-12-02T09:42:17.915152+00:00
-- url     : https://prove2.me/theorems/1e542b00-189e-5a5d-94e8-603bb5922370
-- statement:
--   For finite bases $A,B$ and a bijection $e:A\simeq B$, define the complex star algebra equivalence that reindexes both rows and columns by $e$. It preserves addition, multiplication, the identity, and adjoints, and is used to express the same physical operator in different bases.
-- source:
--   HKOT23 Appendix C and its BHH16, Schur-Weyl, and exact gate-synthesis dependencies. Source-aligned local formalization: Section5TraceTools.lean. https://arxiv.org/pdf/1208.0692v4

import Mathlib
section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

open scoped Matrix ComplexOrder MatrixOrder

noncomputable def section5_reindex_hom {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (e : α ≃ β) :
    Matrix α α ℂ ≃⋆ₐ[ℂ] Matrix β β ℂ :=
  { Matrix.reindexAlgEquiv ℂ ℂ e with
    map_smul' := by intro r A; ext i j; rfl
    map_star' := by intro A; ext i j; rfl }





end


