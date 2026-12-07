-- Prove2me | Definitions.hex_54.hex_e4.Def_WeilConjectures_CurveTrace_PerfectHomotopyPowerTransport
-- name    : WeilConjectures_CurveTrace_PerfectHomotopyPowerTransport
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-07T07:06:28.369214+00:00
-- url     : https://prove2.me/theorems/54e45966-ae06-501d-b55d-0aab62682ceb
-- title:
--   Powers of an endomorphism transported along a homotopy equivalence, up to homotopy
-- statement:
--   Let $V$ be a preadditive category, $e\colon C\simeq D$ a homotopy equivalence of homological complexes in $V$ (of any shape), with forward map $e$ and chosen inverse $e^{-1}$, and $\varphi$ an endomorphism of $D$.
--
--   The file contains one definition.
--
--   - `homotopy_transportEnd_pow`: for every natural number $n$, a homotopy between $(e\,;\varphi\,;e^{-1})^n$ and $e\,;\varphi^n\,;e^{-1}$, as endomorphisms of $C$.
--
--   Here $u\,;v$ denotes $u$ followed by $v$.
--
--   **Formalization Note.** The homotopy is data, obtained from the equality of the two maps in the homotopy category by `HomotopyCategory.homotopyOfEq`.
-- source:
--   Auxiliary statement of this formalization (standard homological algebra, no specific source). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.Algebra.Category.ModuleCat.Limits
import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.Algebra.Group.Subgroup.Finite
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import Mathlib.Algebra.Homology.Homotopy
import Mathlib.Algebra.Homology.HomotopyCategory
import Mathlib.Algebra.Homology.ShortComplex.ShortExact
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.Ring.NegOnePow
import Mathlib.CategoryTheory.Conj
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.LinearAlgebra.Pi
import Mathlib.RingTheory.Finiteness.Projective
set_option autoImplicit false

noncomputable section

open CategoryTheory

namespace WeilConjectures.CurveTrace

variable {V : Type*} [Category* V] [Preadditive V] {I : Type*} {s : ComplexShape I}
  {C D : HomologicalComplex V s} (e : HomotopyEquiv C D) (φ : End D)

def _root_.WeilConjectures.CurveTrace.homotopy_transportEnd_pow (n : ℕ) :
    Homotopy ((End.of (e.hom ≫ φ ≫ e.inv)) ^ n) (e.hom ≫ (φ ^ n) ≫ e.inv) := by
  apply HomotopyCategory.homotopyOfEq
  let Q := HomotopyCategory.quotient V s
  let α := (HomotopyCategory.isoOfHomotopyEquiv e).symm
  have h : Q.map (e.hom ≫ φ ≫ e.inv) = α.conj (Q.map φ) := by
    simp only [α, Iso.conj_apply, Iso.symm_inv, Iso.symm_hom,
      HomotopyCategory.isoOfHomotopyEquiv_hom, HomotopyCategory.isoOfHomotopyEquiv_inv,
      Functor.map_comp]
    rfl
  change Q.map ((End.of (e.hom ≫ φ ≫ e.inv)) ^ n) = Q.map (e.hom ≫ (φ ^ n) ≫ e.inv)
  calc
    _ = (Q.mapEnd C (e.hom ≫ φ ≫ e.inv)) ^ n := (Q.mapEnd C).map_pow _ n
    _ = α.conj (Q.map φ) ^ n := congrArg (fun a : End (Q.obj C) => a ^ n) h
    _ = α.conj ((Q.mapEnd D φ) ^ n) := (α.conj_pow (Q.map φ) n).symm
    _ = _ := by
      rw [← (Q.mapEnd D).map_pow φ n]
      simp only [α, Iso.conj_apply, Iso.symm_inv, Iso.symm_hom,
        HomotopyCategory.isoOfHomotopyEquiv_hom, HomotopyCategory.isoOfHomotopyEquiv_inv,
        Functor.map_comp]
      rfl

end WeilConjectures.CurveTrace

end


