-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.Geo.Tor.dvd_of_tensor
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T03:44:57.026139+00:00
-- url     : https://prove2.me/submissions/a8385e22-c1ce-4094-a1c3-96dd4fef4b91

import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_d4.hex_86.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsLieBasis
import Definitions.hex_46.hex_90.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DivCalc
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor
open AlgebraicGeometry CategoryTheory Limits TopologicalSpace Opposite TensorProduct
open ReciprocityTheory.ChartRestriction.G.Semi
namespace ReciprocityTheory.ChartRestriction.G.Geo.Tor
theorem _root_.solution {V F A : Type} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V] [Field F] [Algebra V F]
    [CommRing A] [Algebra V A] [Module.Flat V A] {ϖ : V} (hϖ : Irreducible ϖ) (v : AddValuation F (WithTop ℚ))
    (hinj : Function.Injective (algebraMap V F)) (h0 : ∀ t, 0 ≤ v (algebraMap V F t)) (h1 : 0 < v (algebraMap V F ϖ))
    {n : ℕ} (b : Fin n → F) (hb : ∀ i, 0 < v (b i)) (a : A) (c : Fin n → A)
    (h : a ⊗ₜ[V] (1 : F) = ∑ i, c i ⊗ₜ[V] b i) : algebraMap V A ϖ ∣ a := by
  classical
  let R : Subring F :=
    { carrier := {x | 0 ≤ v x}
      mul_mem' := fun {x y} hx hy => by
        show 0 ≤ v (x * y)
        rw [v.map_mul]
        exact add_nonneg hx hy
      one_mem' := by
        show 0 ≤ v 1
        rw [v.map_one]
      add_mem' := fun {x y} hx hy => le_trans (le_min hx hy) (v.map_add x y)
      zero_mem' := by
        show 0 ≤ v 0
        rw [v.map_zero]
        exact le_top
      neg_mem' := fun {x} hx => by
        show 0 ≤ v (-x)
        rw [v.map_neg]
        exact hx }
  let mI : Ideal R :=
    { carrier := {x | 0 < v (x : F)}
      add_mem' := fun {x y} hx hy => lt_of_lt_of_le (lt_min hx hy) (v.map_add _ _)
      zero_mem' := by
        show 0 < v ((0 : R) : F)
        rw [Subring.coe_zero, v.map_zero]
        exact WithTop.coe_lt_top 0
      smul_mem' := fun c x hx => by
        show 0 < v ((c : F) * (x : F))
        rw [v.map_mul]
        exact lt_of_lt_of_le hx (le_add_of_nonneg_left c.2) }
  have hm1 : (1 : R) ∉ mI := by
    show ¬ (0 < v ((1 : R) : F))
    rw [Subring.coe_one, v.map_one]
    exact lt_irrefl 0
  let iota : V →+* R := (algebraMap V F).codRestrict R h0
  letI : Algebra V R := iota.toAlgebra
  haveI hmax : (Ideal.span {ϖ} : Ideal V).IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible hϖ
  have hI : ∀ t ∈ (Ideal.span {ϖ} : Ideal V), (Ideal.Quotient.mk mI).comp iota t = 0 := by
    intro t ht
    obtain ⟨y, rfl⟩ := Ideal.mem_span_singleton'.mp ht
    rw [RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem]
    show 0 < v (algebraMap V F (y * ϖ))
    rw [map_mul, v.map_mul]
    exact lt_of_lt_of_le h1 (le_add_of_nonneg_left (h0 y))
  letI : Field (V ⧸ (Ideal.span {ϖ} : Ideal V)) := Ideal.Quotient.field _
  let phi : V ⧸ (Ideal.span {ϖ} : Ideal V) →+* R ⧸ mI :=
    Ideal.Quotient.lift (Ideal.span {ϖ}) ((Ideal.Quotient.mk mI).comp iota) hI
  haveI : Nontrivial (R ⧸ mI) :=
    ⟨⟨1, 0, fun e => hm1 (Ideal.Quotient.eq_zero_iff_mem.mp ((map_one (Ideal.Quotient.mk mI)).trans e))⟩⟩
  letI : Algebra (V ⧸ (Ideal.span {ϖ} : Ideal V)) (R ⧸ mI) := phi.toAlgebra
  haveI : IsScalarTower V (V ⧸ (Ideal.span {ϖ} : Ideal V)) (R ⧸ mI) :=
    IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  obtain ⟨lam, hlam⟩ := LinearMap.exists_leftInverse_of_injective
    (Algebra.linearMap (V ⧸ (Ideal.span {ϖ} : Ideal V)) (R ⧸ mI)) (LinearMap.ker_eq_bot.mpr phi.injective)
  have hlam1 : lam 1 = 1 := by
    have := LinearMap.congr_fun hlam 1
    simpa using this
  let mu : R →ₗ[V] V ⧸ (Ideal.span {ϖ} : Ideal V) :=
    (lam.restrictScalars V) ∘ₗ (Ideal.Quotient.mkₐ V mI).toLinearMap
  let incl : R →ₗ[V] F :=
    { toFun := fun x => (x : F)
      map_add' := fun _ _ => rfl
      map_smul' := fun c x => by
        show ((c • x : R) : F) = c • (x : F)
        rw [Algebra.smul_def, Algebra.smul_def]
        rfl }
  have hincl : Function.Injective incl := Subtype.val_injective
  let b' : Fin n → R := fun i => ⟨b i, (hb i).le⟩
  have hR : a ⊗ₜ[V] (1 : R) = ∑ i, c i ⊗ₜ[V] b' i := by
    apply Module.Flat.lTensor_preserves_injective_linearMap (M := A) incl hincl
    simp only [map_sum, LinearMap.lTensor_tmul]
    exact h
  have hmu1 : mu 1 = 1 := by
    show lam (Ideal.Quotient.mk mI 1) = 1
    rw [map_one, hlam1]
  have hmub : ∀ i, mu (b' i) = 0 := by
    intro i
    show lam (Ideal.Quotient.mk mI (b' i)) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr (hb i), map_zero]
  have hk : a ⊗ₜ[V] (1 : V ⧸ (Ideal.span {ϖ} : Ideal V)) = 0 := by
    have e := congrArg (LinearMap.lTensor A mu) hR
    simp only [map_sum, LinearMap.lTensor_tmul, hmu1, hmub, TensorProduct.tmul_zero,
      Finset.sum_const_zero] at e
    exact e
  have hq : (Submodule.Quotient.mk a : A ⧸ (Ideal.span {ϖ} : Ideal V) • (⊤ : Submodule V A)) = 0 := by
    rw [← (TensorProduct.tensorQuotEquivQuotSMul A (Ideal.span {ϖ})).apply_symm_apply
      (Submodule.Quotient.mk a), TensorProduct.tensorQuotEquivQuotSMul_symm_mk, hk, map_zero]
  rw [Submodule.Quotient.mk_eq_zero, Submodule.ideal_span_singleton_smul,
    Submodule.mem_smul_pointwise_iff_exists] at hq
  obtain ⟨y, -, hy⟩ := hq
  exact ⟨y, by rw [← hy, Algebra.smul_def]⟩
end ReciprocityTheory.ChartRestriction.G.Geo.Tor
