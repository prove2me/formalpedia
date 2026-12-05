-- Prove2me | Definitions.hex_06.hex_52.Def_WeilConjectures_Etale_QuotientDomainVanishingHeavy
-- name    : WeilConjectures_Etale_QuotientDomainVanishingHeavy
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T07:27:01.542127+00:00
-- url     : https://prove2.me/theorems/06527a52-1795-502e-87fc-d8c64c1df562
-- title:
--   Vanishing of $H^1$ with finite constant coefficients on basic opens of a quotient of a nice domain
-- statement:
--   Let $R$ be an integrally closed domain whose fraction field is separably closed, $\pi:R\to S$ surjective, $M$ a finite abelian group and $h\in S$. Every class in $\operatorname{Ext}^1(\mathbb Z[D(h)],\underline M)$ on $(\operatorname{Spec}S)_{ét}$ is zero (`ext_one_basicOpen_eq_zero`). This heavy companion holds this statement, which the corresponding light bundle leaves aside.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Theorem 82.7 (tag 09ZI, Gabber): for a henselian pair $(A,I)$ and a torsion sheaf $F$, $H^q(\operatorname{Spec}A,F)=H^q(\operatorname{Spec}A/I,F|_Z)$, p. 151. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Theorems.hex_90.hex_06.Thm_WeilConjectures_Etale_B7_nonempty_section_away
import Theorems.hex_4f.hex_dd.Thm_WeilConjectures_Etale_Torsor_exists_finiteEtale_restrict_eq_zero
import Definitions.hex_5b.hex_6b.Def_WeilConjectures_Etale_QuotientDomainVanishing

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Vanishing of $H^1$ with finite constant coefficients on basic opens of a quotient of a nice domain -/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite Abelian AlgebraicGeometry

namespace WeilConjectures.Etale.B7

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

universe u

variable {R K S : Type u} [CommRing R] [IsDomain R] [IsIntegrallyClosed R] [Field K]
  [Algebra R K] [IsFractionRing R K] [IsSepClosed K] [CommRing S]

local notation "𝕏" => Torsor.SpecR S

variable (K) in
include K in

theorem ext_one_basicOpen_eq_zero (π : R →+* S) (hπ : Function.Surjective π) (M : Ab.{u + 1})
    [Finite M] (h : S)
    (ξ : Ext (freeSheaf (Scheme.smallEtaleTopology 𝕏) (oE (bO S h))) (const 𝕏 M) 1) : ξ = 0 := by
  let U := (bO S h).toScheme
  let j : U ⟶ 𝕏 := (bO S h).ι
  let θ := basicOpenIsoSpecAway (R := CommRingCat.of S) h
  let e1 : oE (bO S h) ≅ (etaleMap j).obj (topEtale U) :=
    MorphismProperty.Over.isoMk (Iso.refl _) (by exact Category.id_comp _)
  let ξ1 := (extRestrEquiv j (topEtale U) (const 𝕏 M) 1).symm
    ((Ext.mk₀ ((freeSheafFunctor _).map e1.inv)).comp ξ (zero_add 1))
  let ιM : (restr j).obj (const 𝕏 M) ≅ const U M := (restrIsoPullback j).app _ ≪≫ constIso j M
  let ξ2 := ξ1.comp (Ext.mk₀ ιM.hom) (add_zero 1)
  obtain ⟨C, _, _, _, hfin, hff, hC⟩ := Torsor.exists_finiteEtale_restrict_eq_zero θ M ξ2
  obtain ⟨s⟩ := nonempty_section_away K π hπ h (C := C)
  let σ : topEtale U ⟶ Torsor.obj θ C := topToAway h ≫ Torsor.homOf θ s
  have h2 : ξ2 = 0 := by
    have hid : σ ≫ Torsor.toTop (Torsor.obj θ C) = 𝟙 _ := Torsor.toTop_unique _ _
    have e : ξ2 = (Ext.mk₀ ((freeSheafFunctor _).map σ)).comp
        ((Ext.mk₀ ((freeSheafFunctor _).map (Torsor.toTop (Torsor.obj θ C)))).comp ξ2
          (zero_add 1)) (zero_add 1) := by
      rw [← Ext.comp_assoc_of_second_deg_zero, Ext.mk₀_comp_mk₀,
        ← (freeSheafFunctor _).map_comp, hid, CategoryTheory.Functor.map_id, Ext.mk₀_id_comp]
    rw [e, hC, Ext.comp_zero]
  have h1 : ξ1 = 0 := by
    have := congrArg (fun y ↦ y.comp (Ext.mk₀ ιM.inv) (add_zero 1)) h2
    simp only [ξ2, Ext.zero_comp] at this
    rwa [Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀, Iso.hom_inv_id, Ext.comp_mk₀_id]
      at this
  have h0 : (Ext.mk₀ ((freeSheafFunctor _).map e1.inv)).comp ξ (zero_add 1) = 0 := by
    have := congrArg (extRestrEquiv j (topEtale U) (const 𝕏 M) 1) h1
    simpa [ξ1] using this
  have := congrArg (fun y ↦ (Ext.mk₀ ((freeSheafFunctor _).map e1.hom)).comp y (zero_add 1)) h0
  simp only [Ext.comp_zero] at this
  rwa [← Ext.comp_assoc_of_second_deg_zero, Ext.mk₀_comp_mk₀, ← (freeSheafFunctor _).map_comp,
    Iso.hom_inv_id, CategoryTheory.Functor.map_id, Ext.mk₀_id_comp] at this

end WeilConjectures.Etale.B7


