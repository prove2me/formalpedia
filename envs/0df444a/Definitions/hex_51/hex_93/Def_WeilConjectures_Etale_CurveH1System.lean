-- Prove2me | Definitions.hex_51.hex_93.Def_WeilConjectures_Etale_CurveH1System
-- name    : WeilConjectures_Etale_CurveH1System
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T15:26:55.392818+00:00
-- url     : https://prove2.me/theorems/5193f1df-2183-5f03-8ef1-a30a6bcb0567
-- title:
--   Roots of unity on a proper smooth curve identified with constant coefficients
-- statement:
--   - `hIso e i`: an isomorphism of abelian étale sheaves $F\cong G$ induces an additive isomorphism $H^i(F)\cong H^i(G)$ (any scheme, universe $u$).
--   - Throughout, $k$ is a field, $X$ an integral scheme (universe $0$) and $c:X\to\operatorname{Spec}k$ smooth of relative dimension $1$, with $k$ algebraically closed and $c$ proper. Fix a prime $\ell$ invertible in $k$ and a compatible system of primitive roots of unity: $\zeta_\nu$ a primitive $\ell^{\nu+1}$-th root of unity with $\zeta_{\nu+1}^\ell=\zeta_\nu$. Then `zetaIso ν` is the isomorphism $\mathbb Z/\ell^{\nu+1}\cong\mu_{\ell^{\nu+1}}$ of étale sheaves sending $1$ to $\zeta_\nu$. These isomorphisms are compatible with reduction $\mathbb Z/\ell^{\nu+2}\to\mathbb Z/\ell^{\nu+1}$ and the map $\mu_{\ell^{\nu+2}}\to\mu_{\ell^{\nu+1}}$, $t\mapsto t^\ell$, on cohomology (`zetaIso_redH`).
--   - The function field of $X$ has principal divisors in the sense of `AlgebraicCurve.HasPrincipalDivisors` (`hasPrincipalDivisors_ff`).
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Lemma 69.1 (tag 03RQ): cohomology of $\mu_n$ on a smooth projective curve over an algebraically closed field, p. 111. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_51.hex_ae.Def_WeilConjectures_CurveSetup
import Definitions.hex_3e.hex_62.Def_WeilConjectures_Curve_PicPic0
import Definitions.hex_37.hex_b8.Def_WeilConjectures_Etale_CurveCohomology
import Definitions.hex_af.hex_e7.Def_WeilConjectures_Etale_FreeSystem
import Definitions.hex_0c.hex_7e.Def_WeilConjectures_Etale_RootsTower
import Definitions.hex_b2.hex_49.Def_WeilConjectures_ProjectiveProper

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Roots of unity on a proper smooth curve identified with constant coefficients -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.Etale

set_option backward.isDefEq.respectTransparency.types false

universe u

/-- The additive isomorphism on cohomology induced by an isomorphism of abelian étale sheaves. -/
def hIso {X : Scheme.{u}} {F G : SmallEtaleAbelianSheaf X} (e : F ≅ G) (i : ℕ) : F.H i ≃+ G.H i where
  toFun := Sheaf.H.map e.hom i
  invFun := Sheaf.H.map e.inv i
  left_inv x := by rw [← Sheaf.H.map_comp_apply, e.hom_inv_id, Sheaf.H.map_id_apply]
  right_inv x := by rw [← Sheaf.H.map_comp_apply, e.inv_hom_id, Sheaf.H.map_id_apply]
  map_add' := map_add _

@[simp] lemma hIso_apply {X : Scheme.{u}} {F G : SmallEtaleAbelianSheaf X} (e : F ≅ G) (i : ℕ)
    (x : F.H i) : hIso e i x = Sheaf.H.map e.hom i x :=
  rfl

variable {X : Scheme.{0}} [IsIntegral X] {k : Type} [Field k] [IsAlgClosed k]
  (c : X ⟶ Spec (CommRingCat.of k)) [SmoothOfRelativeDimension 1 c] [IsProper c]
  (ℓ : ℕ) [Fact ℓ.Prime] (hℓ : (ℓ : k) ≠ 0)
  {ζ : ℕ → k} (hζ : ∀ ν, IsPrimitiveRoot (ζ ν) (ℓ ^ (ν + 1))) (hζℓ : ∀ ν, ζ (ν + 1) ^ ℓ = ζ ν)

/-- The isomorphism from the constant sheaf `ℤ/ℓ^(ν+1)` to `μ_{ℓ^(ν+1)}` given by the chosen root of unity. -/
abbrev zetaIso (ν : ℕ) : constZN X (ℓ ^ (ν + 1)) ≅ mu X (ℓ ^ (ν + 1)) :=
  constIsoMu c (ℓ ^ (ν + 1)) (hζ ν)

include hζℓ in

lemma zetaIso_redH (ν i : ℕ) (x : Hfin ℓ X (ν + 1) i) :
    Sheaf.H.map (zetaIso c ℓ hζ ν).hom i (redH ℓ X ν i x) =
      Sheaf.H.map (muMap (ℓ ^ (ν + 1)) ℓ) i (Sheaf.H.map (zetaIso c ℓ hζ (ν + 1)).hom i x) := by
  have h := phi_redZN c (ℓ ^ (ν + 1)) ℓ (ζ := ζ (ν + 1)) (ζ' := ζ ν) (hζ (ν + 1)) (hζ ν) (hζℓ ν)
  change Sheaf.H.map (phi c (ℓ ^ (ν + 1)) (hζ ν)) i
      (Sheaf.H.map ((constantSheaf (Scheme.smallEtaleTopology X) Ab.{1}).map
        (redZN (ℓ ^ (ν + 1)) ℓ)) i x) =
    Sheaf.H.map (muMap (ℓ ^ (ν + 1)) ℓ) i (Sheaf.H.map (phi c (ℓ ^ (ν + 1) * ℓ) (hζ (ν + 1))) i x)
  rw [← Sheaf.H.map_comp_apply, ← Sheaf.H.map_comp_apply, h]

omit [IsAlgClosed k] in
lemma natCast_pow_ne_zero (hℓ : (ℓ : k) ≠ 0) (m : ℕ) : ((ℓ ^ m : ℕ) : k) ≠ 0 := by
  rw [Nat.cast_pow]
  exact pow_ne_zero _ hℓ

omit [IsAlgClosed k] [IsProper c] in
lemma hasPrincipalDivisors_ff :
    letI := ffAlg c
    AlgebraicCurve.HasPrincipalDivisors k X.functionField :=
  letI := ffAlg c
  (WeilConjectures.isCurveOver_functionField c).toHasPrincipalDivisors

variable (hdiv : letI := ffAlg c; ∀ y : AlgebraicCurve.Pic0 k X.functionField, ∃ x, ℓ • x = y)
  {r : ℕ} (hcard : letI := ffAlg c; ∀ ν,
    Nat.card (tors (AlgebraicCurve.Pic0 k X.functionField) (ℓ ^ (ν + 1))) = ℓ ^ (r * (ν + 1)))

end WeilConjectures.Etale


