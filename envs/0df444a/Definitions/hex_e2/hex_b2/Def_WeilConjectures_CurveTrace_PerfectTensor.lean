-- Prove2me | Definitions.hex_e2.hex_b2.Def_WeilConjectures_CurveTrace_PerfectTensor
-- name    : WeilConjectures_CurveTrace_PerfectTensor
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-07T07:55:16.58518+00:00
-- url     : https://prove2.me/theorems/e2b2ddea-4510-5139-9bb3-fb32356fddd1
-- title:
--   The tensor product of a complex of modules with a fixed module, with finite projective terms
-- statement:
--   Let $R$ be a commutative ring, $N$ an $R$-module and $C$ a cochain complex of $R$-modules indexed by $\mathbb Z$.
--
--   - `tensorComplex`: the complex with terms $C^n\otimes_RN$ and differentials $d\otimes\mathrm{id}_N$ (an abbreviation).
--   - `tensorComplex_moduleFinite`, `tensorComplex_moduleProjective`: if all terms of $C$ and $N$ are finite and projective $R$-modules, then every term $C^n\otimes_RN$ is a finite $R$-module, and every term is a projective $R$-module. Registered as instances.
--
--   **Formalization Note.** The file states nothing about the cohomology of the tensor complex.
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
import Mathlib.Algebra.Homology.ShortComplex.ShortExact
import Mathlib.Algebra.Module.Projective
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.Ring.NegOnePow
import Mathlib.Data.Fintype.BigOperators
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.TensorProduct.Associator
import Mathlib.LinearAlgebra.TensorProduct.Map
import Mathlib.RingTheory.Finiteness.Projective
import Mathlib.RingTheory.TensorProduct.Finite
set_option autoImplicit false

noncomputable section

open TensorProduct CategoryTheory

namespace WeilConjectures.CurveTrace

variable {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

variable {C : CochainComplex (ModuleCat R) ℤ}


abbrev _root_.WeilConjectures.CurveTrace.tensorComplex (C : CochainComplex (ModuleCat R) ℤ) : CochainComplex (ModuleCat R) ℤ where
  X n := ModuleCat.of R (C.X n ⊗[R] N)
  d i j := ModuleCat.ofHom (TensorProduct.map (C.d i j).hom LinearMap.id)
  shape i j hij := by
    rw [C.shape i j hij, ModuleCat.hom_zero, TensorProduct.map_zero_left, ModuleCat.ofHom_zero]
  d_comp_d' i j k _ _ := by
    rw [← ModuleCat.ofHom_comp, ← TensorProduct.map_comp, LinearMap.id_comp]
    rw [show (C.d j k).hom.comp (C.d i j).hom = 0 by
      rw [← ModuleCat.hom_comp, HomologicalComplex.d_comp_d, ModuleCat.hom_zero]]
    rw [TensorProduct.map_zero_left, ModuleCat.ofHom_zero]

variable [∀ n, Module.Finite R (C.X n)] [∀ n, Module.Projective R (C.X n)]
  [Module.Finite R N] [Module.Projective R N]

instance _root_.WeilConjectures.CurveTrace.tensorComplex_moduleFinite (n : ℤ) : Module.Finite R ((WeilConjectures.CurveTrace.tensorComplex (N := N) C).X n) :=
  Module.Finite.tensorProduct R (C.X n) N

instance _root_.WeilConjectures.CurveTrace.tensorComplex_moduleProjective (n : ℤ) : Module.Projective R ((WeilConjectures.CurveTrace.tensorComplex (N := N) C).X n) :=
  inferInstance

end WeilConjectures.CurveTrace

end


