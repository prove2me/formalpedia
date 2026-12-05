-- Prove2me | Definitions.hex_16.hex_b8.Def_WeilConjectures_Etale_AffineLineChartLerayIsoHeavy2
-- name    : WeilConjectures_Etale_AffineLineChartLerayIsoHeavy2
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-03T23:52:14.255727+00:00
-- url     : https://prove2.me/theorems/16b8f0a1-30da-5e0b-9c13-b300b80b9e09
-- title:
--   Leray isomorphism $R^2f_!\cong R^2\pi_!\circ u_!$ for a quasi-finite chart over the affine line
-- statement:
--   Let $\ell$, $K$, $A$ be as for the affine-line trace, $X$ a noetherian scheme and $u:X\to\mathbb A^1_A$ with a compactification model $c$ whose proper part is finite, and $c_f$ a compactification model of the composite $f:X\to\mathbb A^1_A\to\operatorname{Spec}A$ whose proper part is locally projective over $K$. Write $R^qf_!=R^qp_*\circ j_!$ for a morphism $f=p\circ j$ with $j$ an open immersion and $p$ proper (`RfShriek.higher j p q`).
--
--   `affineLineChartLerayIso` is an isomorphism, natural in $\nu$, between $R^2f_!$ and $R^2\pi_!\circ R^0u_!$ applied to the system $\nu\mapsto\mathbb Z/\ell^{\nu+1}$ of constant sheaves on $X$.
-- source:
--   M. Artin, A. Grothendieck, J.-L. Verdier, SGA 4, Théorie des topos et cohomologie étale des schémas, tome 3, re-edition (Exposés IX–XIX), Exposé XVII, 5.1.8 (composition of $Rf_!$), PDF p. 224. E. Freitag, R. Kiehl, Etale Cohomology and the Weil Conjecture, Springer, 1988, Chapter II, §1, the trace map for the affine line $\mathbb A^1_S$ defined through $\mathbb P^1_S$, and its composition with the trace of a quasi-finite map, pp. 140–141 (PDF pp. 156–157). M. Artin, A. Grothendieck, J.-L. Verdier, SGA 4, Théorie des topos et cohomologie étale des schémas, tome 3, re-edition (Exposés IX–XIX), Exposé XVIII, Théorème 2.9 (the trace morphism $\mathrm{Tr}_f$ and its compatibility with composition), PDF p. 364. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_3a.hex_20.Def_WeilConjectures_PoincareDuality_FundSuccProjective
import Definitions.hex_ec.hex_8f.Def_WeilConjectures_PoincareDuality_TraceFKAffineTopTransport
import Definitions.hex_26.hex_71.Def_WeilConjectures_PoincareDuality_TraceFKRelativeAffineStep
import Definitions.hex_c4.hex_dc.Def_WeilConjectures_PoincareDuality_TraceFKRelativePolynomialGeometry
import Definitions.hex_79.hex_4a.Def_WeilConjectures_PoincareDuality_TraceFKLerayNativeLevelsHeavy

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Leray isomorphism $R^2f_!\cong R^2\pi_!\circ u_!$ for a quasi-finite chart over the affine line -/

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.ProjLine
open WeilConjectures.TraceFormula.Additivity (LocallyProjective)
open WeilConjectures.PoincareDuality WeilConjectures.PoincareDuality.TraceFK

namespace WeilConjectures.Etale

set_option backward.isDefEq.respectTransparency.types false in

/-- The isomorphism between `R²f_!` and `R²π_! ∘ R⁰u_!` on the constant system `ℤ/ℓ^(ν+1)` of `X`. -/
def affineLineChartLerayIso (ℓ : ℕ) [Fact ℓ.Prime] (K : Type) [Field K] [PerfectField K]
    (hℓ : (ℓ : K) ≠ 0) (A : Type) [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
    {X : Scheme.{0}} [TopologicalSpace.NoetherianSpace X]
    (u : X ⟶ Spec (.of (Polynomial A))) (c : Model u) [IsFinite c.p]
    (cf : Model (u ≫ Spec.map (CommRingCat.ofHom (Polynomial.C : A →+* Polynomial A))))
    (hf : LocallyProjective K cf.p) :
    CurveTr.Dsh ℓ X ⋙ RfShriek.higher cf.j cf.p 2 ≅
      CurveTr.Dsh ℓ X ⋙ RfShriek.higher c.j c.p 0 ⋙ RfShriek.higher (P1.ιU A) (P1.π A) 2 := by
  letI : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing K A
  letI : IsLocallyNoetherian (Spec (.of A)) := inferInstance
  letI : IsLocallyNoetherian (Spec (.of (Polynomial A))) := inferInstance
  let w := Spec.map (CommRingCat.ofHom (algebraMap K A))
  letI : LocallyOfFiniteType w := by
    change LocallyOfFiniteType (Spec.map (CommRingCat.ofHom (algebraMap K A)))
    rw [HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)]
    exact RingHom.finiteType_algebraMap.mpr inferInstance
  have hq : LocallyProjective K (P1.π A) := by
    simpa only [Iso.refl_hom, Category.comp_id] using
      WeilConjectures.TraceFormula.Glue.locallyProjective_P1_π_comp K A (Iso.refl (Spec (.of A)))
  have hr : LocallyProjective K c.p := by
    have : IsIso (WeilConjectures.TraceFormula.Additivity.PN.toSpec (Polynomial A) 0) := by
      rw [WeilConjectures.TraceFormula.Additivity.PN.toSpec_eq_π]; infer_instance
    obtain ⟨m, ιZ, hZ, hZπ⟩ := WeilConjectures.PoincareDuality.FundSucc.exists_closedImmersion_PN_of_finite
      (𝟙 (Spec (.of (Polynomial A)))) c.p 0
      (inv (WeilConjectures.TraceFormula.Additivity.PN.toSpec (Polynomial A) 0)) (IsIso.inv_hom_id _)
    have : IsClosedImmersion ιZ := hZ
    exact WeilConjectures.PoincareDuality.FundSucc.locallyProjective_of_closedImmersion K (Polynomial A)
      c.p m ιZ (by rw [hZπ, Category.comp_id])
  have hfac : cf.j ≫ cf.p = ((c.j ≫ c.p) ≫ P1.ιU A) ≫ P1.π A := by
    rw [cf.fac, c.fac, Category.assoc, P1.ιU_π]
  haveI : SmoothOfRelativeDimension 1 (P1.ιU A ≫ P1.π A) := by
    simpa only [Nat.zero_add] using
      (inferInstance : SmoothOfRelativeDimension (0 + 1) (P1.ιU A ≫ P1.π A))
  have hd (s : Spec (.of A)) :
      topologicalKrullDim ↥((P1.ιU A ≫ P1.π A).base ⁻¹' {s}) ≤ ((1 : ℕ) : WithBot ℕ∞) := by
    by_cases h : ((P1.ιU A ≫ P1.π A).base ⁻¹' {s}).Nonempty
    · exact le_of_eq (SmoothOfRelativeDimension.topologicalKrullDim_preimage_singleton_eq _ 1 s h)
    · have : IsEmpty (TopologicalSpace.IrreducibleCloseds ↥((P1.ιU A ≫ P1.π A).base ⁻¹' {s})) :=
        ⟨fun T ↦ by
          obtain ⟨x, _⟩ := T.isIrreducible'.nonempty
          exact h ⟨x.val, x.property⟩⟩
      rw [topologicalKrullDim, Order.krullDim_eq_bot]
      exact bot_le
  have he (y : Spec (.of (Polynomial A))) :
      topologicalKrullDim ↥((c.j ≫ c.p).base ⁻¹' {y}) ≤ 0 := by
    have hdis := (c.j ≫ c.p).isDiscrete_preimage_singleton y
    have : DiscreteTopology ↥((c.j ≫ c.p).base ⁻¹' {y}) := isDiscrete_iff_discreteTopology.mp hdis
    exact topologicalKrullDim_zero_of_discreteTopology _
  have hY : IsUnit (ℓ : Γ(Spec (.of (Polynomial A)), ⊤)) :=
    isUnit_natCast (Spec.map (CommRingCat.ofHom (Polynomial.C : A →+* Polynomial A)) ≫ w) ℓ hℓ
  have hS : IsUnit (ℓ : Γ(Spec (.of A), ⊤)) := isUnit_natCast w ℓ hℓ
  exact lerayNativeLevelsNatIso w cf.j cf.p (P1.ιU A) (P1.π A) c.j c.p hf hq hr hfac 1 0 ℓ
    hd he hY hS

end WeilConjectures.Etale


