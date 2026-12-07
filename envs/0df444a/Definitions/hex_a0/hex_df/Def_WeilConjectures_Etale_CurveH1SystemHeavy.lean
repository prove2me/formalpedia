-- Prove2me | Definitions.hex_a0.hex_df.Def_WeilConjectures_Etale_CurveH1SystemHeavy
-- name    : WeilConjectures_Etale_CurveH1SystemHeavy
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T15:32:51.918702+00:00
-- url     : https://prove2.me/theorems/a0dfc138-4497-562a-9a61-2b8a1927fe0f
-- title:
--   $H^1$ of a proper smooth curve with coefficients $\mathbb Z/\ell^{\nu+1}$ as a compatible free system
-- statement:
--   Throughout, $k$ is a field, $X$ an integral scheme (universe $0$) and $c:X\to\operatorname{Spec}k$ smooth of relative dimension $1$, with $k$ algebraically closed and $c$ proper; $\ell$ is a prime invertible in $k$ with a compatible system of primitive roots of unity $(\zeta_\nu)$. Assume that $\operatorname{Pic}^0$ of the function field is $\ell$-divisible and that its $\ell^{\nu+1}$-torsion has $\ell^{r(\nu+1)}$ elements for all $\nu$, for some $r$.
--   - `curveH1Equiv ν`: an additive isomorphism $H^1(X_{ét},\mathbb Z/\ell^{\nu+1})\cong(\mathbb Z/\ell^{\nu+1})^r$, through $\mu_{\ell^{\nu+1}}$ and the $\ell^{\nu+1}$-torsion of $\operatorname{Pic}$, using the two hypotheses on $\operatorname{Pic}^0$.
--   - These isomorphisms commute with reduction modulo $\ell^{\nu+1}$ (`curveH1Equiv_redH`), so they form a free system of rank $r$ in degree $1$ (`H1System`).
--   - Under $H^1(\mu_n)\cong\operatorname{Pic}[n]$, the map induced by $\mu_{b\ell}\to\mu_b$ is multiplication by $\ell$ (`H1muEquivPic_muMap`).
--
--   This heavy companion holds these statements, which the bundle on roots of unity leaves aside.
-- source:
--   E. Freitag, R. Kiehl, Etale Cohomology and the Weil Conjecture, Ergebnisse 3. Folge 13, Springer, 1988, Chapter I, §5, Proposition 5.1 (cohomology of $\mu_n$ on a complete smooth curve: $H^1=\,_n\mathrm{Pic}\,X$, $H^2=\mathbb Z/n$, $H^q=0$ for $q>2$), p. 53 (PDF p. 69). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_e9.hex_ba.Def_WeilConjectures_Etale_CurveCohomologyHeavy2
import Definitions.hex_51.hex_93.Def_WeilConjectures_Etale_CurveH1System

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # $H^1$ of a proper smooth curve with coefficients $\mathbb Z/\ell^{\nu+1}$ as a compatible free system -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.Etale

set_option backward.isDefEq.respectTransparency.types false

universe u

variable {X : Scheme.{0}} [IsIntegral X] {k : Type} [Field k] [IsAlgClosed k]
  (c : X ⟶ Spec (CommRingCat.of k)) [SmoothOfRelativeDimension 1 c] [IsProper c]
  (ℓ : ℕ) [Fact ℓ.Prime] (hℓ : (ℓ : k) ≠ 0)
  {ζ : ℕ → k} (hζ : ∀ ν, IsPrimitiveRoot (ζ ν) (ℓ ^ (ν + 1))) (hζℓ : ∀ ν, ζ (ν + 1) ^ ℓ = ζ ν)

lemma coe_H1muEquivPic (n : ℕ) [NeZero n] (hn : (n : k) ≠ 0) (x : (mu X n).H 1) :
    letI := ffAlg c
    (H1muEquivPic c n hn x : AlgebraicCurve.Pic k X.functionField) =
      (picEquivH1Gm c).symm (Sheaf.H.map (kernel.ι (n • 𝟙 (Gm X))) 1 x) :=
  rfl

lemma H1muEquivPic_muMap (b : ℕ) [NeZero b] (hb : (b : k) ≠ 0) (hbℓ : ((b * ℓ : ℕ) : k) ≠ 0)
    (y : (mu X (b * ℓ)).H 1) :
    letI := ffAlg c
    (H1muEquivPic c b hb (Sheaf.H.map (muMap b ℓ) 1 y) : AlgebraicCurve.Pic k X.functionField) =
      ℓ • (H1muEquivPic c (b * ℓ) hbℓ y : AlgebraicCurve.Pic k X.functionField) := by
  rw [coe_H1muEquivPic, coe_H1muEquivPic, H_map_ι_muMap, map_nsmul]

variable (hdiv : letI := ffAlg c; ∀ y : AlgebraicCurve.Pic0 k X.functionField, ∃ x, ℓ • x = y)
  {r : ℕ} (hcard : letI := ffAlg c; ∀ ν,
    Nat.card (tors (AlgebraicCurve.Pic0 k X.functionField) (ℓ ^ (ν + 1))) = ℓ ^ (r * (ν + 1)))

/-- The isomorphism between `H^1(X, ℤ/ℓ^(ν+1))` and `(ℤ/ℓ^(ν+1))^r` built from the Picard group. -/
def curveH1Equiv (ν : ℕ) : Hfin ℓ X ν 1 ≃+ (Fin r → ZMod (ℓ ^ (ν + 1))) :=
  letI := ffAlg c
  haveI := hasPrincipalDivisors_ff c
  (hIso (zetaIso c ℓ hζ ν) 1).trans ((H1muEquivPic c (ℓ ^ (ν + 1))
    (natCast_pow_ne_zero ℓ hℓ _)).trans ((Curve.torsPicEquiv (ℓ ^ (ν + 1))
      (pow_ne_zero _ (Fact.out : ℓ.Prime).ne_zero)).symm.trans (tateEquiv hdiv hcard ν)))

include hζℓ in

theorem curveH1Equiv_redH (ν : ℕ) (x : Hfin ℓ X (ν + 1) 1) (j : Fin r) :
    curveH1Equiv c ℓ hℓ hζ hdiv hcard ν (redH ℓ X ν 1 x) j =
      redZ ν (curveH1Equiv c ℓ hℓ hζ hdiv hcard (ν + 1) x j) := by
  letI := ffAlg c
  haveI := hasPrincipalDivisors_ff c
  set T := fun m ↦ Curve.torsPicEquiv (K := k) (F := X.functionField) (ℓ ^ m)
    (pow_ne_zero _ (Fact.out : ℓ.Prime).ne_zero)
  set y := Sheaf.H.map (zetaIso c ℓ hζ (ν + 1)).hom 1 x
  have key : (T (ν + 1)).symm (H1muEquivPic c (ℓ ^ (ν + 1)) (natCast_pow_ne_zero ℓ hℓ _)
      (Sheaf.H.map (muMap (ℓ ^ (ν + 1)) ℓ) 1 y)) =
      mulL ℓ ν ((T (ν + 1 + 1)).symm (H1muEquivPic c (ℓ ^ (ν + 1 + 1))
        (natCast_pow_ne_zero ℓ hℓ _) y)) := by
    apply (T (ν + 1)).injective
    rw [AddEquiv.apply_symm_apply]
    apply Subtype.ext
    rw [H1muEquivPic_muMap c ℓ (ℓ ^ (ν + 1)) _ (natCast_pow_ne_zero ℓ hℓ (ν + 1 + 1)) y]
    change _ = Curve.toPic k X.functionField (ℓ • _)
    rw [map_nsmul]
    congr 1
    exact (congrArg Subtype.val ((T (ν + 1 + 1)).apply_symm_apply _)).symm
  change tateEquiv hdiv hcard ν ((T (ν + 1)).symm (H1muEquivPic c (ℓ ^ (ν + 1))
      (natCast_pow_ne_zero ℓ hℓ _) (Sheaf.H.map (zetaIso c ℓ hζ ν).hom 1 (redH ℓ X ν 1 x)))) j = _
  rw [zetaIso_redH c ℓ hζ hζℓ, key, tateEquiv_mulL]
  rfl

/-- The free system of rank `r` formed by `H^1(X, ℤ/ℓ^(ν+1))` for all `ν`. -/
def H1System : FreeSystem ℓ X 1 r where
  e := curveH1Equiv c ℓ hℓ hζ hdiv hcard
  compat := curveH1Equiv_redH c ℓ hℓ hζ hζℓ hdiv hcard

end WeilConjectures.Etale


