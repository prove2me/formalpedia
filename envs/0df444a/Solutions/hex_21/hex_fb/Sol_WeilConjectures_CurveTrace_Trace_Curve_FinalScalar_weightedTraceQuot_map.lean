-- Prove2me | solution 1 for WeilConjectures.CurveTrace.Trace.Curve.FinalScalar.weightedTraceQuot_map
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-07T14:24:28.783046+00:00
-- url     : https://prove2.me/submissions/2b16214e-8fae-4a17-b6d4-2a4f11adae70

import Mathlib.Algebra.Algebra.Opposite
import Mathlib.Algebra.Algebra.Tower
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.Group.Conj
import Mathlib.Algebra.Group.Subgroup.Finite
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Module.Equiv.Opposite
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.MonoidAlgebra.Module
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.LinearAlgebra.Trace
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.RingTheory.Finiteness.Projective
import Definitions.hex_b4.hex_c8.Def_WeilConjectures_CurveTrace_PerfectCommutator
import Definitions.hex_ee.hex_df.Def_WeilConjectures_CurveTrace_PerfectFree
import Definitions.hex_b4.hex_55.Def_WeilConjectures_CurveTrace_PerfectParallelIntegralFrameCharacters
import Definitions.hex_46.hex_81.Def_WeilConjectures_CurveTrace_PerfectTrace
import Definitions.hex_e0.hex_c4.Def_WeilConjectures_CurveTrace_PerfectTraceQuotMap
import Definitions.hex_e5.hex_0b.Def_WeilConjectures_CurveTrace_PerfectWeightedCharacter
set_option autoImplicit false

attribute [local instance] WeilConjectures.CurveTrace.IntegralFrameTrace.regularFinite
attribute [local instance] WeilConjectures.CurveTrace.IntegralFrameTrace.regularFree

section

noncomputable section

open LinearMap Finsupp Module

namespace WeilConjectures.CurveTrace

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

lemma _root_.WeilConjectures.CurveTrace.DualBasis.rawTrace_ofBasis {ι : Type*} [Fintype ι] (b : Basis ι R M) (f : M →ₗ[R] M) :
    (WeilConjectures.CurveTrace.DualBasis.ofBasis b).rawTrace f = ∑ i, b.coord i (f (b i)) := rfl


theorem _root_.WeilConjectures.CurveTrace.hsTrace_eq_linearMap_trace [Module.Free R M] [Module.Finite R M] (f : M →ₗ[R] M) :
    WeilConjectures.CurveTrace.traceQuotAddEquiv (WeilConjectures.CurveTrace.hsTrace f) = LinearMap.trace R M f := by
  classical
  let b := Module.Free.chooseBasis R M
  have hraw : (WeilConjectures.CurveTrace.DualBasis.ofBasis b).rawTrace f = LinearMap.trace R M f := by
    rw [WeilConjectures.CurveTrace.DualBasis.rawTrace_ofBasis, LinearMap.trace_eq_matrix_trace R b, Matrix.trace]
    simp_rw [Matrix.diag_apply, LinearMap.toMatrix_apply, ← Basis.coord_apply]
  rw [WeilConjectures.CurveTrace.hsTrace_eq_of_dualBasis (WeilConjectures.CurveTrace.DualBasis.ofBasis b), WeilConjectures.CurveTrace.DualBasis.trace, WeilConjectures.CurveTrace.traceQuotAddEquiv_mk, hraw]

end WeilConjectures.CurveTrace

end

end

section

noncomputable section

open scoped BigOperators

namespace WeilConjectures.CurveTrace.GroupWeightedTrace

variable (k G : Type*) [CommRing k] [Group G] [Fintype G]

local instance _root_.WeilConjectures.CurveTrace.GroupWeightedTrace.regularFree : Module.Free k (MonoidAlgebra k G) :=
  Module.Free.of_basis (MonoidAlgebra.basis G k)

local instance _root_.WeilConjectures.CurveTrace.GroupWeightedTrace.regularFinite : Module.Finite k (MonoidAlgebra k G) :=
  Module.Finite.of_basis (MonoidAlgebra.basis G k)

theorem _root_.WeilConjectures.CurveTrace.GroupWeightedTrace.trace_mulLeftRight (a : MonoidAlgebra k G) (g : G) :
    LinearMap.trace k (MonoidAlgebra k G)
      (LinearMap.mulLeftRight k (a, MonoidAlgebra.single g 1)) =
      ∑ h : G, a.coeff (h * g⁻¹ * h⁻¹) := by
  classical
  rw [LinearMap.trace_eq_matrix_trace k (MonoidAlgebra.basis G k), Matrix.trace]
  apply Finset.sum_congr rfl
  intro h _
  simp only [Matrix.diag_apply, LinearMap.toMatrix_apply,
    MonoidAlgebra.basis_apply, LinearMap.mulLeftRight_apply]
  change ((a * MonoidAlgebra.single h 1) * MonoidAlgebra.single g 1).coeff h = _
  simp only [MonoidAlgebra.coeff_mul_single_apply, mul_one]

theorem _root_.WeilConjectures.CurveTrace.GroupWeightedTrace.weightedRepresentationTrace_regular (a : MonoidAlgebra k G) (g : G) :
    WeilConjectures.CurveTrace.Balanced.weightedRepresentationTrace k (MonoidAlgebra k G) (MonoidAlgebra k G)
      (LinearMap.mulRight (MonoidAlgebra k G) (MonoidAlgebra.single g 1)) a =
      ∑ h : G, a.coeff (h * g⁻¹ * h⁻¹) := by
  change WeilConjectures.CurveTrace.traceQuotAddEquiv (WeilConjectures.CurveTrace.hsTrace
    (((LinearMap.mulRight (MonoidAlgebra k G) (MonoidAlgebra.single g 1)).restrictScalars k).comp
      (Algebra.lsmul k k (MonoidAlgebra k G) a))) = _
  rw [WeilConjectures.CurveTrace.hsTrace_eq_linearMap_trace]
  exact WeilConjectures.CurveTrace.GroupWeightedTrace.trace_mulLeftRight k G a g

end WeilConjectures.CurveTrace.GroupWeightedTrace

end

end

section

attribute [local instance] WeilConjectures.CurveTrace.GroupWeightedTrace.regularFinite
attribute [local instance] WeilConjectures.CurveTrace.GroupWeightedTrace.regularFree
noncomputable section

set_option autoImplicit false

namespace WeilConjectures.CurveTrace.IntegralFrameTrace

variable (k G : Type*) [CommRing k] [Group G] [Fintype G]

@[simp] theorem _root_.WeilConjectures.CurveTrace.IntegralFrameTrace.weightedTraceQuot_mk (g : G) (a : MonoidAlgebra k G) :
    WeilConjectures.CurveTrace.IntegralFrameTrace.weightedTraceQuot k G g (WeilConjectures.CurveTrace.traceQuotMk a) =
      LinearMap.trace k (MonoidAlgebra k G)
        (LinearMap.mulLeftRight k (a, MonoidAlgebra.single g 1)) :=
  (WeilConjectures.CurveTrace.GroupWeightedTrace.weightedRepresentationTrace_regular k G a g).trans
    (WeilConjectures.CurveTrace.GroupWeightedTrace.trace_mulLeftRight k G a g).symm

end WeilConjectures.CurveTrace.IntegralFrameTrace

end

end

section

attribute [local instance] WeilConjectures.CurveTrace.GroupWeightedTrace.regularFinite
attribute [local instance] WeilConjectures.CurveTrace.GroupWeightedTrace.regularFree
noncomputable section

set_option autoImplicit false

set_option Elab.async false

set_option maxHeartbeats 400000

open scoped BigOperators

namespace WeilConjectures.CurveTrace.Trace.Curve.FinalScalar

open WeilConjectures.CurveTrace

variable {A B : Type*} [CommRing A] [CommRing B]
  (G : Type*) [Group G] [Fintype G]

theorem _root_.solution (φ : A →+* B) (g : G)
    (x : WeilConjectures.CurveTrace.TraceQuot (R := MonoidAlgebra A G)) :
    φ (WeilConjectures.CurveTrace.IntegralFrameTrace.weightedTraceQuot A G g x) =
      WeilConjectures.CurveTrace.IntegralFrameTrace.weightedTraceQuot B G g
        (WeilConjectures.CurveTrace.traceQuotMap (MonoidAlgebra.mapRingHom G φ) x) := by
  induction x using Quotient.inductionOn with
  | h a =>
    change φ (WeilConjectures.CurveTrace.IntegralFrameTrace.weightedTraceQuot A G g (WeilConjectures.CurveTrace.traceQuotMk a)) =
      WeilConjectures.CurveTrace.IntegralFrameTrace.weightedTraceQuot B G g
        (WeilConjectures.CurveTrace.traceQuotMap (MonoidAlgebra.mapRingHom G φ) (WeilConjectures.CurveTrace.traceQuotMk a))
    rw [WeilConjectures.CurveTrace.traceQuotMap_mk, WeilConjectures.CurveTrace.IntegralFrameTrace.weightedTraceQuot_mk,
      WeilConjectures.CurveTrace.IntegralFrameTrace.weightedTraceQuot_mk,
      WeilConjectures.CurveTrace.GroupWeightedTrace.trace_mulLeftRight, WeilConjectures.CurveTrace.GroupWeightedTrace.trace_mulLeftRight,
      map_sum]
    apply Finset.sum_congr rfl
    intro t _
    simp only [MonoidAlgebra.coeff_mapRingHom]

end WeilConjectures.CurveTrace.Trace.Curve.FinalScalar

end

end
