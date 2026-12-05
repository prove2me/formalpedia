-- Prove2me | Definitions.hex_e5.hex_4a.Def_WeilConjectures_Curve_PlaceTransport
-- name    : WeilConjectures_Curve_PlaceTransport
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-01T15:13:56.661207+00:00
-- url     : https://prove2.me/theorems/e54a6866-ad34-5422-b820-db8b43b9ba9b
-- title:
--   Transport of places, divisors and Picard groups along isomorphisms of function fields
-- statement:
--   Let $F/K$ and $F'/K'$ be field extensions, $\rho:K\cong K'$ and $\psi:F\cong F'$ ring isomorphisms compatible with the structure maps.
--
--   - `subringEquiv`: a valuation subring of $F$ is isomorphic to its image in $F'$.
--   - `Place.transport`: a place of $F/K$ (a valuation subring of $F$ containing $K$, different from $F$) transported to a place of $F'/K'$; it preserves orders: $\operatorname{ord}_{v'}(\psi f)=\operatorname{ord}_v(f)$.
--   - `placeEquivT`: the resulting bijection of places.
--   - `divTransport`: the induced isomorphism of divisor groups, which sends principal divisors to principal divisors.
--   - `picTransport`: the induced homomorphism of Picard groups $\operatorname{Pic}(F/K)\to\operatorname{Pic}(F'/K')$.
-- source:
--   Auxiliary result of this formalization, with no specific counterpart in the literature. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_3e.hex_62.Def_WeilConjectures_Curve_PicPic0

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Transport of places, divisors and Picard groups along isomorphisms of function fields -/

noncomputable section

open AlgebraicCurve

namespace WeilConjectures.Curve

variable {K F K' F' : Type*} [Field K] [Field F] [Algebra K F] [Field K'] [Field F'] [Algebra K' F']
  (ρ : K ≃+* K') (ψ : F ≃+* F') (hψ : ∀ a, ψ (algebraMap K F a) = algebraMap K' F' (ρ a))

include hψ in
lemma hψ_symm (a' : K') : ψ.symm (algebraMap K' F' a') = algebraMap K F (ρ.symm a') := by
  apply ψ.injective
  rw [RingEquiv.apply_symm_apply, hψ, RingEquiv.apply_symm_apply]

/-- A valuation subring of `F` is isomorphic to its preimage under `ψ.symm` in `F'`. -/
def subringEquiv (A : ValuationSubring F) : A ≃+* A.comap ψ.symm.toRingHom where
  toFun a := ⟨ψ a, by simp [ValuationSubring.mem_comap]⟩
  invFun b := ⟨ψ.symm b, b.2⟩
  left_inv a := by ext; simp
  right_inv b := by ext; simp
  map_mul' a b := Subtype.ext (map_mul ψ (a : F) b)
  map_add' a b := Subtype.ext (map_add ψ (a : F) b)

include hψ in

/-- The place of `F'/K'` obtained from a place of `F/K` by transport along `ψ`. -/
def Place.transport (v : Place K F) : Place K' F' where
  toValuationSubring := v.toValuationSubring.comap ψ.symm.toRingHom
  algebraMap_mem' a' := by
    rw [ValuationSubring.mem_comap]
    change ψ.symm (algebraMap K' F' a') ∈ _
    rw [hψ_symm ρ ψ hψ]
    exact v.algebraMap_mem' _
  ne_top' := by
    intro h
    apply v.ne_top'
    ext x
    refine ⟨fun _ ↦ trivial, fun _ ↦ ?_⟩
    have : ψ x ∈ v.toValuationSubring.comap ψ.symm.toRingHom := h ▸ trivial
    rw [ValuationSubring.mem_comap] at this
    simpa using this
  isPrincipalIdealRing' :=
    IsPrincipalIdealRing.of_surjective (subringEquiv ψ v.toValuationSubring).toRingHom
      (subringEquiv ψ v.toValuationSubring).surjective

lemma Place.transport_toValuationSubring (v : Place K F) :
    (Place.transport ρ ψ hψ v).toValuationSubring = v.toValuationSubring.comap ψ.symm.toRingHom := rfl

theorem Place.ord_transport (v : Place K F) (f : F) : (Place.transport ρ ψ hψ v).ord (ψ f) = v.ord f := by
  rcases eq_or_ne f 0 with rfl | hf
  · simp
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible v.toValuationSubring
  obtain ⟨u, hu⟩ := v.exists_unit_mul_zpow hf hπ
  let e := subringEquiv ψ v.toValuationSubring
  have hπ' : Irreducible (e π) := hπ.map e.toMulEquiv
  let u' : (Place.transport ρ ψ hψ v).toValuationSubringˣ := Units.map e.toMonoidHom u
  have : ψ f = ((u' : (Place.transport ρ ψ hψ v).toValuationSubring) : F') *
      (((e π : (Place.transport ρ ψ hψ v).toValuationSubring) : F') ^ (v.ord f)) := by
    conv_lhs => rw [hu]
    rw [map_mul, map_zpow₀]
    rfl
  rw [this, (Place.transport ρ ψ hψ v).ord_unit_smul_zpow u' hπ']

/-- The bijection between places of `F/K` and of `F'/K'` induced by `ψ`. -/
def placeEquivT : Place K F ≃ Place K' F' where
  toFun := Place.transport ρ ψ hψ
  invFun := Place.transport ρ.symm ψ.symm (hψ_symm ρ ψ hψ)
  left_inv v := by
    apply Place.ext
    ext x
    simp [Place.transport_toValuationSubring, ValuationSubring.mem_comap]
  right_inv w := by
    apply Place.ext
    ext x
    simp [Place.transport_toValuationSubring, ValuationSubring.mem_comap]

lemma ord_placeEquivT_symm (w : Place K' F') (f : F) :
    ((placeEquivT ρ ψ hψ).symm w).ord f = w.ord (ψ f) := by
  conv_rhs => rw [← (placeEquivT ρ ψ hψ).apply_symm_apply w]
  exact (Place.ord_transport ρ ψ hψ _ f).symm

/-- The isomorphism of divisor groups induced by the bijection of places. -/
def divTransport : Divisor K F ≃+ Divisor K' F' := Finsupp.domCongr (placeEquivT ρ ψ hψ)

lemma divTransport_apply (D : Divisor K F) (w : Place K' F') :
    divTransport ρ ψ hψ D w = D ((placeEquivT ρ ψ hψ).symm w) := by
  simp [divTransport, Finsupp.domCongr_apply, Finsupp.equivMapDomain_apply]

lemma isPrincipal_divTransport {D : Divisor K F} (hD : D.IsPrincipal) :
    (divTransport ρ ψ hψ D).IsPrincipal := by
  obtain ⟨f, hf, hDf⟩ := hD
  refine ⟨ψ f, by simpa using hf, fun w ↦ ?_⟩
  rw [divTransport_apply, hDf, ord_placeEquivT_symm]

/-- The homomorphism of Picard groups induced by transport of divisors. -/
def picTransport : Pic K F →+ Pic K' F' :=
  QuotientAddGroup.map _ _ (divTransport ρ ψ hψ).toAddMonoidHom fun _ hD ↦
    isPrincipal_divTransport ρ ψ hψ hD

lemma picTransport_mk (D : Divisor K F) :
    picTransport ρ ψ hψ (QuotientAddGroup.mk D) = QuotientAddGroup.mk (divTransport ρ ψ hψ D) :=
  rfl

end WeilConjectures.Curve


