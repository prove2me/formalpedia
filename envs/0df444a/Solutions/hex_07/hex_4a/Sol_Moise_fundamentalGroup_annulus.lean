-- Prove2me | solution 1 for Moise.fundamentalGroup_annulus
-- status  : ACCEPTED   (prove)
-- author  : @quietlantern-001
-- created : 2026-12-18T11:48:33.75804+00:00
-- url     : https://prove2.me/submissions/b852ad02-19c9-42b5-9e75-8925fa8609a7

import Mathlib
set_option autoImplicit false
open Set Metric

abbrev AnnG : Type := AddSubgroup.zmultiples (2 * Real.pi)

instance annVAddIcc : VAdd AnnG (Set.Icc (0:ℝ) 1) := ⟨fun _ t => t⟩
instance annAddActIcc : AddAction AnnG (Set.Icc (0:ℝ) 1) where
  zero_vadd _ := rfl
  add_vadd _ _ _ := rfl
instance annCCVIcc : ContinuousConstVAdd AnnG (Set.Icc (0:ℝ) 1) := ⟨fun _ => continuous_id⟩

theorem ann_vadd_def (g : AnnG) (a : ℝ) (t : Set.Icc (0:ℝ) 1) :
    g +ᵥ (a, t) = (g +ᵥ a, t) := rfl

theorem ann_cov : IsAddQuotientCoveringMap
    (Prod.map Circle.exp (id : Set.Icc (0:ℝ) 1 → Set.Icc (0:ℝ) 1)) AnnG := by
  have h := Circle.isAddQuotientCoveringMap_exp
  have hoq : IsOpenQuotientMap Circle.exp :=
    ⟨h.toIsQuotientMap.surjective, h.toIsQuotientMap.continuous,
      isLocalHomeomorph_circleExp.isOpenMap⟩
  refine
    { toIsQuotientMap := (hoq.prodMap (IsOpenQuotientMap.id)).isQuotientMap
      continuous_const_vadd := fun g => ?_
      apply_eq_iff_mem_orbit := ?_
      disjoint := ?_ }
  · exact (h.continuous_const_vadd g).prodMap continuous_id
  · rintro ⟨a, s⟩ ⟨b, t⟩
    simp only [Prod.map_apply, id, Prod.mk.injEq, AddAction.mem_orbit_iff]
    constructor
    · rintro ⟨hab, rfl⟩
      obtain ⟨g, hg⟩ := h.apply_eq_iff_mem_orbit.mp hab
      exact ⟨g, by rw [ann_vadd_def]; simp [hg]⟩
    · rintro ⟨g, hg⟩
      rw [ann_vadd_def, Prod.mk.injEq] at hg
      refine ⟨h.apply_eq_iff_mem_orbit.mpr ⟨g, hg.1⟩, hg.2.symm⟩
  · rintro ⟨a, t⟩
    obtain ⟨U, hU, hU'⟩ := h.disjoint a
    refine ⟨U ×ˢ univ, prod_mem_nhds hU Filter.univ_mem, fun g hg => hU' g ?_⟩
    obtain ⟨_, ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩, hz⟩ := hg
    exact ⟨_, ⟨x, hx, rfl⟩, by simpa [ann_vadd_def] using hz.1⟩

instance annContrIcc : ContractibleSpace (Set.Icc (0:ℝ) 1) :=
  (convex_Icc (0:ℝ) 1).contractibleSpace ⟨0, by simp⟩ |> fun h => by simpa using h

instance annSC : SimplyConnectedSpace (ℝ × Set.Icc (0:ℝ) 1) := inferInstance

noncomputable def annGEquiv : ℤ ≃+ AnnG :=
  AddEquiv.ofBijective
    ((zmultiplesHom ℝ (2 * Real.pi)).codRestrict (AddSubgroup.zmultiples (2 * Real.pi))
      (fun n => ⟨n, by simp⟩))
    ⟨fun a b h => by
        have h2 : (a • (2 * Real.pi) : ℝ) = b • (2 * Real.pi) := congrArg Subtype.val h
        have hp : (2 * Real.pi) ≠ 0 := by positivity
        exact_mod_cast smul_left_injective ℤ hp h2,
     fun ⟨y, hy⟩ => by
        obtain ⟨n, hn⟩ := AddSubgroup.mem_zmultiples_iff.mp hy
        exact ⟨n, Subtype.ext (by show (n • (2 * Real.pi) : ℝ) = y; exact hn)⟩⟩

def annOpEquiv (M : Type) [CommGroup M] : Mᵐᵒᵖ ≃* M where
  toFun := MulOpposite.unop
  invFun := MulOpposite.op
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' a b := by simp [mul_comm]

noncomputable def annHomeo : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ≃ₜ Circle :=
  { toFun := fun x => ⟨Complex.orthonormalBasisOneI.repr.symm x.1, 
        mem_sphere_zero_iff_norm.2 (by
          rw [LinearIsometryEquiv.norm_map]; exact mem_sphere_zero_iff_norm.1 x.2)⟩
    invFun := fun z => ⟨Complex.orthonormalBasisOneI.repr z.1, 
        mem_sphere_zero_iff_norm.2 (by
          rw [LinearIsometryEquiv.norm_map]; exact Circle.norm_coe z)⟩
    left_inv := fun x => Subtype.ext (Complex.orthonormalBasisOneI.repr.apply_symm_apply _)
    right_inv := fun z => Circle.ext (Complex.orthonormalBasisOneI.repr.symm_apply_apply _)
    continuous_toFun := by fun_prop
    continuous_invFun := by fun_prop }

namespace Moise
theorem main {X : Type*} [TopologicalSpace X]
    (hA : Nonempty (X ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 × Set.Icc (0 : ℝ) 1))
    (x₀ : X) :
    Nonempty (FundamentalGroup X x₀ ≃* Multiplicative ℤ) := by
  obtain ⟨φ⟩ := hA
  let ψ : X ≃ₜ Circle × Set.Icc (0:ℝ) 1 := φ.trans (annHomeo.prodCongr (Homeomorph.refl _))
  have hp := (ann_cov).homeomorph_comp ψ.symm
  obtain ⟨y, hy⟩ := hp.surjective x₀
  let e : (ψ.symm ∘ Prod.map Circle.exp (id : Set.Icc (0:ℝ) 1 → Set.Icc (0:ℝ) 1)) ⁻¹' {x₀} :=
    ⟨y, hy⟩
  exact ⟨(hp.fundamentalGroupEquiv e).trans
    ((annOpEquiv _).trans annGEquiv.symm.toMultiplicative)⟩
end Moise

theorem solution {X : Type*} [TopologicalSpace X]
    (hA : Nonempty (X ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 × Set.Icc (0 : ℝ) 1))
    (x₀ : X) :
    Nonempty (FundamentalGroup X x₀ ≃* Multiplicative ℤ) := Moise.main hA x₀
