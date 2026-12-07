-- Prove2me | Definitions.hex_da.hex_2d.Def_WeilConjectures_CurveTrace_PerfectGroupScalarFinite
-- name    : WeilConjectures_CurveTrace_PerfectGroupScalarFinite
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-07T08:07:58.604289+00:00
-- url     : https://prove2.me/theorems/da2dde89-ad81-5197-a3a3-1acb7fa7b98f
-- title:
--   Extension of scalars to a finite ring preserves finiteness of modules, also over group algebras
-- statement:
--   Let $f\colon R\to S$ be a homomorphism of commutative rings with $S$ finite, and $G$ a monoid.
--
--   - `GroupScalarChange.finite_native_extension`: if $N$ is an $R$-module with finitely many elements, then $S\otimes_RN$ has finitely many elements.
--   - `GroupScalarChange.finite_obj`: if $P$ is an $R[G]$-module with finitely many elements, its extension of scalars to $S[G]$ has finitely many elements.
--   - `GroupScalarChange.complex_finite`: for a complex $K$ of $R[G]$-modules, if $K^i$ is finite then the degree-$i$ term of the extended complex is finite. Registered as an instance.
--
--   **Formalization Note.** Finiteness is finiteness of the underlying sets. $R$, $S$, $G$ are in `Type`.
-- source:
--   Auxiliary result of this formalization, with no specific counterpart in the literature. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.Algebra.Homology.Additive
import Mathlib.Algebra.Homology.Homotopy
import Mathlib.Algebra.Homology.QuasiIso
import Mathlib.CategoryTheory.Action.Limits
import Mathlib.CategoryTheory.Adjunction.Basic
import Mathlib.CategoryTheory.Preadditive.Projective.Preserves
import Mathlib.RepresentationTheory.Rep.Iso
import Mathlib.RingTheory.Finiteness.Cardinality
import Mathlib.RingTheory.TensorProduct.Finite
import Definitions.hex_bc.hex_a2.Def_WeilConjectures_CurveTrace_PerfectGroupScalarChange
import Definitions.hex_a0.hex_48.Def_WeilConjectures_CurveTrace_PerfectGroupScalarComplex
set_option autoImplicit false

noncomputable section

open CategoryTheory

namespace WeilConjectures.CurveTrace.GroupScalarChange

variable (R S : Type) [CommRing R] [CommRing S] (f : R →+* S) [Finite S]

theorem _root_.WeilConjectures.CurveTrace.GroupScalarChange.finite_native_extension (N : ModuleCat.{1} R) [Finite N] :
    Finite ((ModuleCat.extendScalars f).obj N) := by
  letI := f.toAlgebra
  haveI : Module.Finite R N := Module.Finite.of_finite
  change Finite (TensorProduct R S N)
  exact Module.finite_of_finite S

variable (G : Type) [Monoid G]

theorem _root_.WeilConjectures.CurveTrace.GroupScalarChange.finite_obj (P : ModuleCat.{1} (MonoidAlgebra R G)) [Finite P] :
    Finite ((WeilConjectures.CurveTrace.GroupScalarChange.extendScalars R S G f).obj P) := by
  let A := (WeilConjectures.CurveTrace.GroupScalarChange.modulesToActions R G).functor.obj P
  haveI : Finite A.V := by
    change Finite (RestrictScalars R (MonoidAlgebra R G) P)
    exact Finite.of_equiv P (RestrictScalars.addEquiv R (MonoidAlgebra R G) P).symm.toEquiv
  haveI : Finite ((ModuleCat.extendScalars f).obj A.V) := WeilConjectures.CurveTrace.GroupScalarChange.finite_native_extension R S f A.V
  let B := ((ModuleCat.extendScalars f).mapAction G).obj A
  let V := (Rep.ActionToRep S G).obj B
  haveI : Finite V := by
    change Finite ((ModuleCat.extendScalars f).obj A.V)
    infer_instance
  change Finite V.ρ.asModule
  exact Finite.of_equiv V V.ρ.asModuleEquiv.toEquiv.symm

instance _root_.WeilConjectures.CurveTrace.GroupScalarChange.complex_finite (K : CochainComplex (ModuleCat.{1} (MonoidAlgebra R G)) ℤ)
    (i : ℤ) [Finite (K.X i)] : Finite ((WeilConjectures.CurveTrace.GroupScalarChange.complex R S G f K).X i) :=
  WeilConjectures.CurveTrace.GroupScalarChange.finite_obj R S f G (K.X i)

end WeilConjectures.CurveTrace.GroupScalarChange

end


