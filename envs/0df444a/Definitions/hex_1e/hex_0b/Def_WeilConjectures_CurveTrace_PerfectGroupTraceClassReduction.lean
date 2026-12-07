-- Prove2me | Definitions.hex_1e.hex_0b.Def_WeilConjectures_CurveTrace_PerfectGroupTraceClassReduction
-- name    : WeilConjectures_CurveTrace_PerfectGroupTraceClassReduction
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-07T07:06:22.504597+00:00
-- url     : https://prove2.me/theorems/1e0bea92-45ca-5d46-94b5-298f8033b7c3
-- title:
--   Change of coefficients on formal combinations of conjugacy classes of a group
-- statement:
--   Let $\delta\colon R\to S$ be a homomorphism of commutative rings and $G$ a group. Write $R[\mathrm{Cl}(G)]$ for the finitely supported functions from the set $\mathrm{Cl}(G)$ of conjugacy classes of $G$ to $R$.
--
--   The file contains one definition.
--
--   - `GroupTraceClasses.coefficientChangeClasses`: the additive map $R[\mathrm{Cl}(G)]\to S[\mathrm{Cl}(G)]$ applying $\delta$ to the coefficients.
--
--   **Formalization Note.** $R[\mathrm{Cl}(G)]$ is `MonoidAlgebra R (ConjClasses G)`, used only as an additive group. The file states no property of this map.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib.Algebra.Group.Conj
import Mathlib.Algebra.Group.Subgroup.Finite
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.MonoidAlgebra.Module
import Mathlib.GroupTheory.QuotientGroup.Basic
set_option autoImplicit false

noncomputable section

namespace WeilConjectures.CurveTrace.GroupTraceClasses

variable {R S : Type*} [CommRing R] [CommRing S] (G : Type*) [Group G] (δ : R →+* S)

def _root_.WeilConjectures.CurveTrace.GroupTraceClasses.coefficientChangeClasses : MonoidAlgebra R (ConjClasses G) →+
    MonoidAlgebra S (ConjClasses G) where
  toFun := MonoidAlgebra.map δ.toAddMonoidHom
  map_zero' := MonoidAlgebra.map_zero _
  map_add' := MonoidAlgebra.map_add _

end WeilConjectures.CurveTrace.GroupTraceClasses

end


