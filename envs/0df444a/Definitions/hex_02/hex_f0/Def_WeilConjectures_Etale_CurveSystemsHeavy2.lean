-- Prove2me | Definitions.hex_02.hex_f0.Def_WeilConjectures_Etale_CurveSystemsHeavy2
-- name    : WeilConjectures_Etale_CurveSystemsHeavy2
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T15:33:41.347052+00:00
-- url     : https://prove2.me/theorems/02f02570-e1ee-57f7-beb1-39d0ced38091
-- title:
--   $H^2$ of a proper smooth curve with coefficients $\mathbb Z/\ell^{\nu+1}$ as a free system of rank one
-- statement:
--   Throughout, $k$ is a field, $X$ an integral scheme (universe $0$) and $c:X\to\operatorname{Spec}k$ smooth of relative dimension $1$, with $k$ algebraically closed and $c$ proper; $\ell$ is a prime invertible in $k$ with a compatible system of primitive roots of unity, and $\operatorname{Pic}^0$ of $K(X)$ is divisible.
--   - `curveH2Equiv ν`: an additive isomorphism $H^2(X_{ét},\mathbb Z/\ell^{\nu+1})\cong(\mathbb Z/\ell^{\nu+1})^1$, through $\mu_{\ell^{\nu+1}}$ and $\operatorname{Pic}/\ell^{\nu+1}\operatorname{Pic}$.
--   - These isomorphisms commute with reduction (`curveH2Equiv_redH`) and form the free system `H2System` of rank $1$ in degree $2$; the class of $w\in\operatorname{Pic}$ in $H^2(\mu_n)$ is the Kummer boundary of its class in $H^1(\mathbb G_m)$ (`picQuotEquivH2mu_mk`).
--
--   This heavy companion holds these statements.
-- source:
--   E. Freitag, R. Kiehl, Etale Cohomology and the Weil Conjecture, Ergebnisse 3. Folge 13, Springer, 1988, Chapter I, §5, Proposition 5.1 (cohomology of $\mu_n$ on a complete smooth curve: $H^1=\,_n\mathrm{Pic}\,X$, $H^2=\mathbb Z/n$, $H^q=0$ for $q>2$), p. 53 (PDF p. 69). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_e9.hex_ba.Def_WeilConjectures_Etale_CurveCohomologyHeavy2
import Definitions.hex_5e.hex_e5.Def_WeilConjectures_Etale_CurveCohomologyHeavy3
import Definitions.hex_67.hex_19.Def_WeilConjectures_Etale_CurveSystems

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # $H^2$ of a proper smooth curve with coefficients $\mathbb Z/\ell^{\nu+1}$ as a free system of rank one -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.Etale

set_option backward.isDefEq.respectTransparency.types false

variable {X : Scheme.{0}} [IsIntegral X] {k : Type} [Field k] [IsAlgClosed k]
  (c : X ⟶ Spec (CommRingCat.of k)) [SmoothOfRelativeDimension 1 c] [IsProper c]
  (ℓ : ℕ) [Fact ℓ.Prime] (hℓ : (ℓ : k) ≠ 0)
  {ζ : ℕ → k} (hζ : ∀ ν, IsPrimitiveRoot (ζ ν) (ℓ ^ (ν + 1))) (hζℓ : ∀ ν, ζ (ν + 1) ^ ℓ = ζ ν)

lemma picQuotEquivH2mu_mk (n : ℕ) [NeZero n] (hn : (n : k) ≠ 0)
    (w : @AlgebraicCurve.Pic k X.functionField _ _ (ffAlg c)) :
    picQuotEquivH2mu c n hn (QuotientAddGroup.mk w) =
      bdry (Kummer.shortExact n (isUnit_natCast c n hn)) 1 (picEquivH1Gm c w) :=
  rfl

lemma H_map_muMap_picQuot (b : ℕ) [NeZero b] (hb : (b : k) ≠ 0) (hbℓ : ((b * ℓ : ℕ) : k) ≠ 0)
    (w : @AlgebraicCurve.Pic k X.functionField _ _ (ffAlg c)) :
    Sheaf.H.map (muMap b ℓ) 2 (picQuotEquivH2mu c (b * ℓ) hbℓ (QuotientAddGroup.mk w)) =
      picQuotEquivH2mu c b hb (QuotientAddGroup.mk w) := by
  rw [picQuotEquivH2mu_mk, picQuotEquivH2mu_mk]
  exact H_map_muMap_bdry b ℓ (isUnit_natCast c _ hbℓ) (isUnit_natCast c b hb) 1 _

variable (hdivAll : letI := ffAlg c;
  ∀ n : ℕ, n ≠ 0 → ∀ x : AlgebraicCurve.Pic0 k X.functionField, ∃ y, n • y = x)

/-- The isomorphism between `H^2(X, ℤ/ℓ^(ν+1))` and `(ℤ/ℓ^(ν+1))^1` given by the degree on `Pic`. -/
def curveH2Equiv (ν : ℕ) : Hfin ℓ X ν 2 ≃+ (Fin 1 → ZMod (ℓ ^ (ν + 1))) :=
  letI := ffAlg c
  haveI := hasPrincipalDivisors_ff c
  (hIso (zetaIso c ℓ hζ ν) 2).trans ((picQuotEquivH2mu c (ℓ ^ (ν + 1))
    (natCast_pow_ne_zero ℓ hℓ _)).symm.trans ((Curve.picQuotEquiv (ℓ ^ (ν + 1))
      (hdivAll _ (pow_ne_zero _ (Fact.out : ℓ.Prime).ne_zero)) (exists_place_deg_one c).choose
        (exists_place_deg_one c).choose_spec).trans (AddEquiv.funUnique (Fin 1) _).symm))

include hζℓ in
theorem curveH2Equiv_redH (ν : ℕ) (x : Hfin ℓ X (ν + 1) 2) (j : Fin 1) :
    curveH2Equiv c ℓ hℓ hζ hdivAll ν (redH ℓ X ν 2 x) j =
      redZ ν (curveH2Equiv c ℓ hℓ hζ hdivAll (ν + 1) x j) := by
  letI := ffAlg c
  haveI := hasPrincipalDivisors_ff c
  set z := Sheaf.H.map (zetaIso c ℓ hζ (ν + 1)).hom 2 x
  have hbℓ : ((ℓ ^ (ν + 1) * ℓ : ℕ) : k) ≠ 0 := natCast_pow_ne_zero ℓ hℓ (ν + 1 + 1)
  change (Curve.picQuotEquiv (ℓ ^ (ν + 1)) (hdivAll _ (pow_ne_zero (ν + 1)
      (Fact.out : ℓ.Prime).ne_zero)) (exists_place_deg_one c).choose
        (exists_place_deg_one c).choose_spec ((picQuotEquivH2mu c (ℓ ^ (ν + 1))
          (natCast_pow_ne_zero ℓ hℓ _)).symm
      (Sheaf.H.map (zetaIso c ℓ hζ ν).hom 2 (redH ℓ X ν 2 x)))) =
    redZ ν (Curve.picQuotEquiv (ℓ ^ (ν + 1) * ℓ) (hdivAll _ (pow_ne_zero (ν + 1 + 1)
      (Fact.out : ℓ.Prime).ne_zero)) (exists_place_deg_one c).choose
        (exists_place_deg_one c).choose_spec ((picQuotEquivH2mu c (ℓ ^ (ν + 1) * ℓ) hbℓ).symm z))
  obtain ⟨w, hw⟩ := QuotientAddGroup.mk_surjective
    ((picQuotEquivH2mu c (ℓ ^ (ν + 1) * ℓ) hbℓ).symm z)
  have hz : z = picQuotEquivH2mu c (ℓ ^ (ν + 1) * ℓ) hbℓ (QuotientAddGroup.mk w) := by
    rw [hw, AddEquiv.apply_symm_apply]
  have h1 : Sheaf.H.map (zetaIso c ℓ hζ ν).hom 2 (redH ℓ X ν 2 x) =
      picQuotEquivH2mu c (ℓ ^ (ν + 1)) (natCast_pow_ne_zero ℓ hℓ _) (QuotientAddGroup.mk w) := by
    rw [zetaIso_redH c ℓ hζ hζℓ, ← H_map_muMap_picQuot c ℓ (ℓ ^ (ν + 1))
      (natCast_pow_ne_zero ℓ hℓ _) hbℓ w]
    exact congrArg _ hz
  rw [h1, AddEquiv.symm_apply_apply, ← hw, Curve.picQuotEquiv_mk, Curve.picQuotEquiv_mk]
  exact (map_intCast (redZ ν) (Curve.picDeg k X.functionField w)).symm

/-- The free system of rank one formed by `H^2(X, ℤ/ℓ^(ν+1))` for all `ν`. -/
def H2System : FreeSystem ℓ X 2 1 where
  e := curveH2Equiv c ℓ hℓ hζ hdivAll
  compat := curveH2Equiv_redH c ℓ hℓ hζ hζℓ hdivAll

end WeilConjectures.Etale


