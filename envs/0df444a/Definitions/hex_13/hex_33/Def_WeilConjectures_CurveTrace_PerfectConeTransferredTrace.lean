-- Prove2me | Definitions.hex_13.hex_33.Def_WeilConjectures_CurveTrace_PerfectConeTransferredTrace
-- name    : WeilConjectures_CurveTrace_PerfectConeTransferredTrace
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-07T07:05:29.510031+00:00
-- url     : https://prove2.me/theorems/13333a47-ffaf-5c98-8d02-42fb0d4416a9
-- title:
--   For a homotopy equivalence $e$, the map $2\cdot\mathrm{id}-e\,;e^{-1}$ is homotopic to the identity
-- statement:
--   Let $\mathcal C$ be a preadditive category and $e\colon K\simeq L$ a homotopy equivalence of cochain complexes indexed by $\mathbb Z$, with forward map $e$ and chosen inverse $e^{-1}$.
--
--   The file contains one definition.
--
--   - `homotopyEquivInverseCorrection`: a homotopy between $\mathrm{id}_K+\mathrm{id}_K-e\,;e^{-1}$ and $\mathrm{id}_K$.
--
--   It is obtained from the equality of the two maps in the homotopy category. The file contains no statement about traces.
--
--   **Formalization Note.** The homotopy is data (a definition), produced by `HomotopyCategory.homotopyOfEq`.
-- source:
--   Auxiliary statement of this formalization (standard homological algebra, no specific source). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.Algebra.Category.ModuleCat.Biproducts
import Mathlib.Algebra.Category.ModuleCat.Limits
import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.Algebra.FiniteSupport.Basic
import Mathlib.Algebra.Group.Subgroup.Finite
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import Mathlib.Algebra.Homology.Homotopy
import Mathlib.Algebra.Homology.HomotopyCategory
import Mathlib.Algebra.Homology.HomotopyCategory.MappingCone
import Mathlib.Algebra.Homology.HomotopyCategory.Pretriangulated
import Mathlib.Algebra.Homology.HomotopyCategory.Shift
import Mathlib.Algebra.Homology.ShortComplex.ShortExact
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.Ring.NegOnePow
import Mathlib.CategoryTheory.Conj
import Mathlib.CategoryTheory.Triangulated.Pretriangulated
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.LinearAlgebra.Pi
import Mathlib.RingTheory.Finiteness.Prod
import Mathlib.RingTheory.Finiteness.Projective
import Mathlib.Tactic.NoncommRing
set_option autoImplicit false

noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex CochainComplex

namespace WeilConjectures.CurveTrace

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

section Correction

variable {C : Type*} [Category* C] [Preadditive C]
  {K L : CochainComplex C ℤ} (e : HomotopyEquiv K L)

def _root_.WeilConjectures.CurveTrace.homotopyEquivInverseCorrection :
    Homotopy (𝟙 K + 𝟙 K - e.hom ≫ e.inv) (𝟙 K) := by
  apply HomotopyCategory.homotopyOfEq
  let Q := HomotopyCategory.quotient C (ComplexShape.up ℤ)
  change Q.map (𝟙 K + 𝟙 K - e.hom ≫ e.inv) = Q.map (𝟙 K)
  rw [Functor.map_sub, Functor.map_add,
    HomotopyCategory.eq_of_homotopy _ _ e.homotopyHomInvId]
  abel

end Correction

end WeilConjectures.CurveTrace

end


