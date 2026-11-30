-- Prove2me | solution 1 for DirichletTransform.denominatorClosure_cancel
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:16:27.449679+00:00
-- url     : https://prove2.me/submissions/f58ea08c-a9aa-453a-848b-8bc6041aaec6

module
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Dimension.Finite
public import Mathlib.RingTheory.FiniteType
public import Definitions.hex_2c.hex_1d.Def_Carlson_Associated_LinearDependence

set_option autoImplicit true
@[expose] public section
open scoped Classical
public section
noncomputable section
open DirichletTransform
namespace DirichletTransform
theorem _root_.solution {A M : Type*} [CommRing A] [IsDomain A]
    [AddCommGroup M] [Module A M] (P : Submodule A M) {c : A} {v : M}
    (hc : c ≠ 0) (hv : c • v ∈ denominatorClosure P) :
    v ∈ denominatorClosure P := by
  obtain ⟨d, hd, hv⟩ := hv
  exact ⟨d * c, mul_ne_zero hd hc, by simpa [mul_smul] using hv⟩
end DirichletTransform
