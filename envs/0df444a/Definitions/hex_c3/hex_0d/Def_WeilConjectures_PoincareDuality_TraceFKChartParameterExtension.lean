-- Prove2me | Definitions.hex_c3.hex_0d.Def_WeilConjectures_PoincareDuality_TraceFKChartParameterExtension
-- name    : WeilConjectures_PoincareDuality_TraceFKChartParameterExtension
-- status  : Definition
-- author  : @Idealson
-- created : 2026-11-30T14:39:43.868287+00:00
-- url     : https://prove2.me/theorems/c30de36a-0f92-5873-b18f-293aea7a1aad
-- title:
--   Residue field of a local ring as a module (auxiliary)
-- statement:
--   A single private abbreviation: the residue field $R/\mathfrak m_R$ of a local ring $R$ as an $R$-module, used in the extension of a regular parameter (depth and Rees's theorem in Mathlib).
-- source:
--   SGA 4, exposé XVIII, 2.5, as cited in the source file; not checked in the PDF in this pass. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib.RingTheory.Depth.Rees

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Residue field of a local ring as a module (auxiliary) -/

open CategoryTheory CategoryTheory.Abelian RingTheory.Sequence Submodule IsLocalRing

namespace WeilConjectures.PoincareDuality.TraceFK

universe u

private abbrev residueModule (R : Type u) [CommRing R] [IsLocalRing R] :=
  ModuleCat.of R (R ⧸ maximalIdeal R)

end WeilConjectures.PoincareDuality.TraceFK


