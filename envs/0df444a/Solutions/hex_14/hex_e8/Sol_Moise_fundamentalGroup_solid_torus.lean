-- Prove2me | solution 1 for Moise.fundamentalGroup_solid_torus
-- status  : ACCEPTED   (prove)
-- author  : @quietlantern-001
-- created : 2026-12-18T12:24:41.052296+00:00
-- url     : https://prove2.me/submissions/5cbf897e-8f03-4153-b30b-59c69349f15d

import Mathlib
set_option autoImplicit false

open scoped ContinuousMap

namespace SolTorus

theorem pi1_equiv_of_hequiv {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (h : X ≃ₕ Y) (x : X) :
    Nonempty (FundamentalGroup X x ≃* FundamentalGroup Y (h.toFun x)) := by
  let E := FundamentalGroupoidFunctor.equivOfHomotopyEquiv h
  refine ⟨MulEquiv.ofBijective (FundamentalGroup.map h.toFun x) ⟨?_, ?_⟩⟩
  · intro a b hab
    exact E.functor.map_injective hab
  · intro b
    exact E.functor.map_surjective b
 

theorem pi1_circle (y : Circle) :
    Nonempty (FundamentalGroup Circle y ≃* Multiplicative ℤ) := by
  have hp := Circle.isAddQuotientCoveringMap_exp
  let e : (Circle.exp ⁻¹' {(1:Circle)}) := ⟨0, by simp⟩
  have hpc : PathConnectedSpace Circle := by
    rw [pathConnectedSpace_iff_univ, ← Circle.exp_surjective.range_eq]
    exact isPathConnected_range Circle.exp.continuous
  let A := hp.fundamentalGroupEquiv e
  let f : ℤ →+ AddSubgroup.zmultiples (2 * Real.pi) :=
    AddMonoidHom.codRestrict (zmultiplesHom ℝ (2 * Real.pi)) _
      (fun n => by simp [zmultiplesHom_apply, AddSubgroup.mem_zmultiples_iff])
  have hf : Function.Bijective f := by
    constructor
    · intro a b hab
      have := congrArg Subtype.val hab
      simp [f, zmultiplesHom_apply] at this
      exact_mod_cast this
    · rintro ⟨x, hx⟩
      obtain ⟨n, hn⟩ := AddSubgroup.mem_zmultiples_iff.1 hx
      exact ⟨n, Subtype.ext (by simpa [f, zmultiplesHom_apply] using hn)⟩
  let B : Multiplicative ℤ ≃* Multiplicative (AddSubgroup.zmultiples (2 * Real.pi)) :=
    AddEquiv.toMultiplicative (AddEquiv.ofBijective f hf)
  let C : (Multiplicative (AddSubgroup.zmultiples (2 * Real.pi)))ᵐᵒᵖ ≃*
      Multiplicative (AddSubgroup.zmultiples (2 * Real.pi)) :=
    { toFun := MulOpposite.unop
      invFun := MulOpposite.op
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_mul' := fun a b => by simp [mul_comm] }
  exact ⟨(FundamentalGroup.fundamentalGroupMulEquivOfPathConnected y 1).trans
    ((A.trans C).trans B.symm)⟩


theorem main {X : Type*} [TopologicalSpace X]
    (hT : Nonempty (X ≃ₜ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 ×
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1))
    (x₀ : X) :
    Nonempty (FundamentalGroup X x₀ ≃* Multiplicative ℤ) := by
  obtain ⟨h⟩ := hT
  -- sphere ≃ₜ Circle
  let L := Complex.orthonormalBasisOneI.repr
  let hS : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ≃ₜ Circle :=
    (Homeomorph.setCongr (by
        ext v
        simp [L, Metric.mem_sphere]) : _ ≃ₜ (L.toHomeomorph '' Metric.sphere (0:ℂ) 1)).trans
      (L.toHomeomorph.image (Metric.sphere (0:ℂ) 1)).symm
  have hD : ContractibleSpace (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
    (convex_closedBall _ _).contractibleSpace ⟨0, by simp⟩
  obtain ⟨u⟩ := ContractibleSpace.hequiv_unit' (X := Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)
  let k : X ≃ₕ Circle :=
    (h.toHomotopyEquiv.trans (u.prodCongr (ContinuousMap.HomotopyEquiv.refl _))).trans
      (((Homeomorph.punitProd _).trans hS).toHomotopyEquiv)
  obtain ⟨a⟩ := pi1_equiv_of_hequiv k x₀
  obtain ⟨b⟩ := pi1_circle (k.toFun x₀)
  exact ⟨a.trans b⟩

end SolTorus

theorem solution {X : Type*} [TopologicalSpace X]
    (hT : Nonempty (X ≃ₜ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 ×
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1))
    (x₀ : X) :
    Nonempty (FundamentalGroup X x₀ ≃* Multiplicative ℤ) := SolTorus.main hT x₀
