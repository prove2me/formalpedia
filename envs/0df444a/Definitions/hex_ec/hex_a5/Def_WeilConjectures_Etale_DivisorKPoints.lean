-- Prove2me | Definitions.hex_ec.hex_a5.Def_WeilConjectures_Etale_DivisorKPoints
-- name    : WeilConjectures_Etale_DivisorKPoints
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T05:21:43.642481+00:00
-- url     : https://prove2.me/theorems/eca5c3e5-1bfe-558a-b5b6-e91f888a2186
-- title:
--   Rational points of the charts of a smooth curve
-- statement:
--   Let $k$ be a field, $X$ an integral scheme (universe $0$) and $c:X\to\operatorname{Spec}k$.
--   - `kPts c`: the set of sections $\operatorname{Spec}k\to X$ of $c$ (the $k$-rational points).
--   - `kappa c hU`: the structure ring map $k\to\Gamma(X,U)$ of an affine open $U$, whose spectrum is $U\to X\to\operatorname{Spec}k$.
--   - For a chart datum $d$ (nonempty affine open $U$, étale $\Gamma(X,U)\to B$, $B$ a Dedekind domain), a $k$-point of the chart composed with $k\to\Gamma(X,U)\to B$ is the identity of $k$; distinct $k$-points of the chart have distinct prime ideals (`ptIdeal_injective`).
--   - For $c$ smooth of relative dimension $1$: the prime of a $k$-point is nonzero (`ptIdeal_ne_bot`); `hos l` is this prime as a height-one prime of $B$, injective in $l$; and an element of the fraction field of the chart has nonzero order at only finitely many $k$-points (`finite_ordAt_ne_zero`).
-- source:
--   Auxiliary constructions of this formalization, no specific source. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_bb.hex_d1.Def_WeilConjectures_Etale_DivisorSheafMap

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Rational points of the charts of a smooth curve -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TensorProduct FiniteFields.Etale IsDedekindDomain

namespace WeilConjectures.Etale

set_option backward.isDefEq.respectTransparency.types false

variable {k : Type} [Field k] {X : Scheme.{0}} (c : X ⟶ Spec (CommRingCat.of k)) [IsIntegral X]

/-- The `k`-rational points of `X`: sections `Spec k → X` of `c`. -/
def kPts : Set (Spec (CommRingCat.of k) ⟶ X) := {s | s ≫ c = 𝟙 _}

/-- The structure ring map `k → Γ(X, U)` of an affine open `U`. -/
def kappa {U : X.Opens} (hU : IsAffineOpen U) : CommRingCat.of k ⟶ Γ(X, U) :=
  Spec.preimage (hU.fromSpec ≫ c)

lemma specMap_kappa {U : X.Opens} (hU : IsAffineOpen U) : Spec.map (kappa c hU) = hU.fromSpec ≫ c :=
  Spec.map_preimage _

namespace ChartData

variable {c} (d : ChartData X)

lemma ρ_comp (l : (etalePt (kPts c)).obj d.obj) :
    kappa c d.hU ≫ d.φ ≫ Spec.preimage l.1 = 𝟙 _ := by
  apply Spec.map_injective
  rw [Spec.map_comp, Spec.map_comp, Spec.map_preimage, specMap_kappa, Spec.map_id]
  have := l.2
  change (l.1 ≫ (Spec.map d.φ ≫ d.hU.fromSpec)) ≫ c = 𝟙 _ at this
  simp only [Category.assoc] at this ⊢
  exact this

lemma ρ_kappa (l : (etalePt (kPts c)).obj d.obj) (a : k) :
    (Spec.preimage l.1) (d.φ (kappa c d.hU a)) = a := by
  have := congrArg (fun f ↦ f.hom a) (d.ρ_comp l)
  simpa using this

lemma ptIdeal_injective {l₁ l₂ : (etalePt (kPts c)).obj d.obj}
    (h : d.ptIdeal l₁.1 = d.ptIdeal l₂.1) : l₁ = l₂ := by
  apply Subtype.ext
  rw [← Spec.map_preimage l₁.1, ← Spec.map_preimage l₂.1]
  congr 1
  ext b
  set a := (Spec.preimage l₁.1) b
  have hb : b - d.φ (kappa c d.hU a) ∈ d.ptIdeal l₁.1 := by
    change (Spec.preimage l₁.1) (b - d.φ (kappa c d.hU a)) = 0
    rw [map_sub, ρ_kappa, sub_self]
  rw [h] at hb
  change (Spec.preimage l₂.1) (b - d.φ (kappa c d.hU a)) = 0 at hb
  rw [map_sub, ρ_kappa, sub_eq_zero] at hb
  exact hb.symm

variable [SmoothOfRelativeDimension 1 c]

attribute [local instance] ChartData.alg Curve.rightAlg

include c in

lemma ptIdeal_ne_bot (l : (etalePt (kPts c)).obj d.obj) : d.ptIdeal l.1 ≠ ⊥ := by
  let ρ := Spec.preimage l.1
  have hsurj : Function.Surjective (ρ.hom.comp d.φ.hom) := fun a ↦
    ⟨kappa c d.hU a, d.ρ_kappa l a⟩
  have hm : (RingHom.ker (ρ.hom.comp d.φ.hom)).IsMaximal :=
    RingHom.ker_isMaximal_of_surjective _ hsurj
  have : SmoothOfRelativeDimension 1 (d.hU.fromSpec ≫ c) :=
    inferInstanceAs (SmoothOfRelativeDimension (0 + 1) (d.hU.fromSpec ≫ c))
  have hdvr := Curve.isDVR_localization_of_smooth (d.hU.fromSpec ≫ c)
    (RingHom.ker (ρ.hom.comp d.φ.hom))
  intro h
  have hker : RingHom.ker (ρ.hom.comp d.φ.hom) = ⊥ := by
    rw [← RingHom.comap_ker]
    change Ideal.comap d.φ.hom (d.ptIdeal l.1) = ⊥
    rw [h]
    let := d.φ.hom.toAlgebra
    exact Ideal.comap_bot_of_injective _ (Curve.injective_algebraMap_of_flat Γ(X, d.U) d.B)
  have hmax : IsLocalRing.maximalIdeal (Localization.AtPrime (RingHom.ker (ρ.hom.comp d.φ.hom))) = ⊥ := by
    rw [← Localization.AtPrime.map_eq_maximalIdeal]
    refine (Ideal.map_eq_bot_iff_le_ker _).2 fun x hx ↦ ?_
    rw [hker, Ideal.mem_bot] at hx
    rw [hx]
    exact (RingHom.ker _).zero_mem
  exact IsDiscreteValuationRing.not_a_field _ hmax

/-- The prime ideal of a rational point of a chart, as a height-one prime of the chart ring. -/
def hos (l : (etalePt (kPts c)).obj d.obj) : HeightOneSpectrum d.B :=
  ⟨d.ptIdeal l.1, inferInstance, d.ptIdeal_ne_bot l⟩

lemma hos_injective : Function.Injective (d.hos (c := c)) := fun _ _ h ↦
  d.ptIdeal_injective (congrArg HeightOneSpectrum.asIdeal h)

lemma finite_ordAt_ne_zero (x : d.L) :
    {l : (etalePt (kPts c)).obj d.obj | d.ordAt l.1 x ≠ 0}.Finite := by
  classical
  have hfin : ({v : HeightOneSpectrum d.B | 1 < v.valuation d.L x} ∪
      {v : HeightOneSpectrum d.B | 1 < v.valuation d.L x⁻¹}).Finite :=
    (HeightOneSpectrum.Support.finite d.B x).union (HeightOneSpectrum.Support.finite d.B x⁻¹)
  refine (hfin.preimage (d.hos_injective (c := c)).injOn).subset fun l hl ↦ ?_
  simp only [Set.mem_ofPred_eq] at hl
  rw [d.ordAt_eq l.1 (d.hos l) rfl] at hl
  have hv : (d.hos l).valuation d.L x ≠ 1 := fun h ↦ hl (by rw [h]; simp)
  rcases eq_or_ne x 0 with rfl | hx0
  · simp at hl
  rcases lt_or_gt_of_ne hv with h | h
  · right
    simp only [Set.mem_ofPred_eq, map_inv₀]
    exact one_lt_inv_iff₀.2 ⟨(Valuation.pos_iff _).2 hx0, h⟩
  · left
    exact h

end ChartData

end WeilConjectures.Etale


