-- Prove2me | Definitions.hex_c6.hex_c7.Def_RPLib_FX_EtArtinVan_026
-- name    : RPLib_FX_EtArtinVan_026
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-09T06:58:26.284309+00:00
-- url     : https://prove2.me/theorems/c6c7a3c0-e970-511b-9084-556e06bf70cb
-- title:
--   Artin vanishing for lisse étale sheaves on the affine line, library file 026
-- statement:
--   File 026 of the library for Artin vanishing of lisse étale sheaves on the affine line: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtCompact_GenPt`: S4-EtCompact, part 39: `H^(n+2)` of `C₁` points and of the generic point of `A¹` (CC2d)
--   * `S4.Def_RP_EtArtinVan_H2Ded`: S4-EtArtinVan, DED-GLS part 4: `H²(Spec A, Λ) = 0` under `KumUnif A d`
--   * `S4.Def_RP_EtArtinVan_DedA`: S4-EtArtinVan, DED-GLS (a): `H²(Spec B, Λ) = 0` for a Dedekind curve ring over `k = k̄`
--   * `S4.Def_RP_EtArtinVan_A1Ex`: S4-EtArtinVan, O3-LISSE (c): right exactness of `H²` on `A¹_k`
--
--   **Formalization note.** One file of a library formalizing the vanishing $H^n(\mathbb{A}^1_k, G) = 0$ for $n \ge 2$ and $G$ a lisse étale sheaf of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`; `IsLisse`; $H^n = \operatorname{Ext}^n(\Lambda_X, G)$), $k$ an algebraic closure of a finite field and $\ell^m \Lambda = 0$ with $\ell$ invertible in $k$: Galois covers and the sheaves $F_V$ attached to representations, cohomology of finite étale pushforwards, $H^2(\operatorname{Spec} B, \Lambda) = 0$ for Dedekind $B$ with $\ell$-divisible class group, and the $\ell$-divisibility of the class group of the integral closure of $k[X]$ in a finite separable extension of $k(X)$. It builds on the curve and Jacobian libraries (`RPLib_F2_*`, `RPLib_FX_GOSC_*`). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   M. Artin, A. Grothendieck, J.-L. Verdier, SGA 4, Exposé X (cohomological dimension of curves), Lecture Notes in Math. 305, Springer (1973); SGA 4 1/2, Arcata (cohomology of curves); E. Freitag, R. Kiehl, Étale Cohomology and the Weil Conjecture, Springer (1988), Chapter I

import Mathlib
import Definitions.hex_eb.hex_46.Def_RPLib_FX_EtArtinVan_025

/-!
# Artin vanishing for lisse étale sheaves on the affine line, library file 026

Declarations of the formalization of H^n(A^1_k, G) = 0 (n >= 2) for lisse étale sheaves G of Λ-modules
on the affine line over an algebraic closure k of a finite field (l^m Λ = 0, l invertible in k): Galois
covers and induced sheaves F_V, finite étale pushforward, H^2 of Dedekind schemes with l-divisible class
group, and the l-divisibility of class groups of integral closures of k[X], re-hosted declaration by
declaration from the library modules below, on top of the curve and Jacobian libraries RPLib_F2_* and
RPLib_FX_GOSC_*. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_EtCompact_GenPt`: S4-EtCompact, part 39: `H^(n+2)` of `C₁` points and of the generic point of `A¹` (CC2d)
* `S4.Def_RP_EtArtinVan_H2Ded`: S4-EtArtinVan, DED-GLS part 4: `H²(Spec A, Λ) = 0` under `KumUnif A d`
* `S4.Def_RP_EtArtinVan_DedA`: S4-EtArtinVan, DED-GLS (a): `H²(Spec B, Λ) = 0` for a Dedekind curve ring over `k = k̄`
* `S4.Def_RP_EtArtinVan_A1Ex`: S4-EtArtinVan, O3-LISSE (c): right exactness of `H²` on `A¹_k`
-/

set_option autoImplicit false

-- ===== S4.Def_RP_EtCompact_GenPt =====
section

/-!
# S4-EtCompact, part 39: `H^(n+2)` of `C₁` points and of the generic point of `A¹` (CC2d)

* `isC1_of_ringEquiv`: `C₁` transfers along ring isomorphisms;
* **`pt_H_eq_zero_of_C1`**: on `X ≅ Spec κ` with `κ` a `C₁` field containing a primitive `ℓ`-th root of unity
  (`ℓ ≠ char κ`) and `ℓ^m = 0` in `Λ`: `H^(n+2)(X, F) = 0` (`hypL_gal` + `pt_H_eq_zero_of_hypL`);
* `H_ptOf_eq_zero_of_C1`: the same on `Spec κ(y)` for a point `y` with `C₁` residue field;
* `isC1_genField_polynomial`: `κ(η)` of `A¹_k = Spec k[X]` is `C₁` (Tsen, `κ(η) ≅ k(X)`), and
  **`H_genPt_eq_zero`**: `H^(n+2)(Spec κ(η), F) = 0` for `k` algebraically closed, `ℓ ≠ char k`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits Polynomial

noncomputable section

namespace RamanujanPetersson.EtCompact

open RamanujanPetersson.EtSheaves RamanujanPetersson.CdOne RamanujanPetersson.Tsen

universe u

section Point

end Point

section Generic

variable (k : Type) [Field k] [IsAlgClosed k]

/-- **`H^(n+2)(Spec κ(η), F) = 0`** at the generic point `η` of `A¹_k`, `k` algebraically closed, `ℓ ≠ char k`,
`ℓ^m = 0` in `Λ`. -/
theorem H_genPt_eq_zero {Λ : Type} [CommRing Λ] (l : ℕ) [Fact l.Prime] (hl : (l : k) ≠ 0) (m : ℕ)
    (hΛ : ((l ^ m : ℕ) : Λ) = 0) (n : ℕ) (F : EtSh Λ (Spec ((Spec (CommRingCat.of k[X])).residueField (GenBr.genPt k[X])))) (e : H Λ F (n + 2)) :
    e = 0 := by
  have : NeZero l := ⟨(Fact.out : l.Prime).ne_zero⟩
  obtain ⟨ζ, hζ⟩ := exists_isPrimitiveRoot_of_ne k hl
  refine H_ptOf_eq_zero_of_C1 (GenBr.genPt k[X]) (isC1_genField_polynomial k) l ?_
    (hζ.map_of_injective (genConst_injective k)) m hΛ n F e
  rw [← map_natCast (genConst k)]
  exact (_root_.map_ne_zero (genConst k)).2 hl

end Generic

end RamanujanPetersson.EtCompact

end

end

-- ===== S4.Def_RP_EtArtinVan_H2Ded =====
section

/-!
# S4-EtArtinVan, DED-GLS part 4: `H²(Spec A, Λ) = 0` under `KumUnif A d`

`A` a noetherian integrally closed domain, `g = gen A`.

* **`lift_all'`**, **`hs_gen'`**: `Hs.lift_all` / `Hs.hs_gen` with `KumUnif A d` in place of a PID (noetherian
  induction on the bad set; the step at `x` (`exists_step'`) creates no new bad point);
* **`H_two_eq_zero_of_kumUnif`**: `H²(Spec κ(η), -) = 0`, `d` a unit with a primitive `d`-th root of unity in `A`,
  `d • Λ = 0`, `KumUnif A d`: `H²(Spec A, Λ) = 0`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

namespace RamanujanPetersson.EtArtinVan.Ded

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtCompact.GenFrac
  RamanujanPetersson.Kummer RamanujanPetersson.EtCompact.LT

section Lift

end Lift

/-- **`H²(Spec A, Λ) = 0`** under `KumUnif A d` when the generic point has `H² = 0` (DED-GLS core). -/
theorem H_two_eq_zero_of_kumUnif (A : Type) [CommRing A] [IsDomain A] [IsIntegrallyClosed A]
    [IsNoetherianRing A] {Λ : Type} [CommRing Λ]
    (hη : ∀ (M : EtSh Λ (Spec ((Spec (CommRingCat.of A)).residueField (GenBr.genPt A)))) (e : H Λ M 2), e = 0)
    {d : ℕ} [NeZero d] (hdA : IsUnit (d : A)) (hK : KumUnif A d) {ζ₀ : A} (hζ₀ : IsPrimitiveRoot ζ₀ d) (hΛ : (d : Λ) = 0)
    (e : H Λ (unitSh Λ (Spec (CommRingCat.of A))) 2) : e = 0 := by
  have hζ : IsPrimitiveRoot (algebraMap A (SeparableClosure (κ0 A)) ζ₀) d :=
    hζ₀.map_of_injective Chart.alg_injective
  have hζG : ∀ σ : Gal (x0 A), σ (algebraMap A (SeparableClosure (κ0 A)) ζ₀) = algebraMap A _ ζ₀ := by
    intro σ
    rw [IsScalarTower.algebraMap_apply A (κ0 A) (SeparableClosure (κ0 A)), AlgEquiv.commutes]
  have hN : ∀ (σ : Gal (x0 A)) (v : stalk Λ (unitSh Λ _) (x0 A)), galRep Λ (unitSh Λ _) (x0 A) σ v = v := by
    intro σ v
    rw [galRep_unitSh]
    rfl
  have hd : ∀ v : stalk Λ (unitSh Λ (Spec ((Spec (CommRingCat.of A)).residueField (GenBr.genPt A)))) (x0 A),
      d • v = 0 := by
    intro v
    rw [← Nat.cast_smul_eq_nsmul Λ, hΛ, zero_smul]
  have h0 := H_push_two_eq_zero' hη (unitSh Λ _) (hs_gen' (unitSh Λ _) hN hdA hK hζ hζG hd)
    (e.comp (Abelian.Ext.mk₀ (SgUnit.unitIsoPush A (Λ := Λ)).hom) (add_zero 2))
  have he : e = (e.comp (Abelian.Ext.mk₀ (SgUnit.unitIsoPush A (Λ := Λ)).hom) (add_zero 2)).comp
      (Abelian.Ext.mk₀ (SgUnit.unitIsoPush A (Λ := Λ)).inv) (add_zero 2) := by
    rw [Abelian.Ext.comp_assoc_of_third_deg_zero, Abelian.Ext.mk₀_comp_mk₀, Iso.hom_inv_id,
      Abelian.Ext.comp_mk₀_id]
  rw [he, h0, Abelian.Ext.zero_comp]

end RamanujanPetersson.EtArtinVan.Ded

end

end

-- ===== S4.Def_RP_EtArtinVan_DedA =====
section

/-!
# S4-EtArtinVan, DED-GLS (a): `H²(Spec B, Λ) = 0` for a Dedekind curve ring over `k = k̄`

`k` algebraically closed, `B` a Dedekind domain over `k` whose fraction field `L` is algebraic over `k(T)`,
`ℓ ≠ char k` prime, `ℓ^m = 0` in `Λ`.

* `pow_root`: `ℓ`-divisible groups are `ℓ^m`-divisible;
* `H_genPt_eq_zero_of_alg`: `H^(n+2)` of the generic point of `Spec B` vanishes (Tsen);
* **`H_two_eq_zero_of_alg`** (DED-GLS): if `ClassGroup B` is `ℓ`-divisible, `H²(Spec B, Λ) = 0`
  (`H_two_eq_zero_of_kumUnif` with `kumUnif_of_classGroup`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits

noncomputable section

namespace RamanujanPetersson.EtArtinVan.Ded

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.Tsen

variable (k : Type) [Field k] [IsAlgClosed k]

/-- **`H^(n+2)(Spec κ(η), F) = 0`** at the generic point of `Spec B` (Tsen). -/
theorem H_genPt_eq_zero_of_alg (B : Type) [CommRing B] [IsDomain B] [Algebra k B]
    (L : Type) [Field L] [Algebra B L] [IsFractionRing B L] [Algebra (RatFunc k) L]
    [Algebra.IsAlgebraic (RatFunc k) L] {Λ : Type} [CommRing Λ] (l : ℕ) [Fact l.Prime] (hl : (l : k) ≠ 0) (m : ℕ)
    (hΛ : ((l ^ m : ℕ) : Λ) = 0) (n : ℕ)
    (F : EtSh Λ (Spec ((Spec (CommRingCat.of B)).residueField (GenBr.genPt B)))) (e : H Λ F (n + 2)) :
    e = 0 := by
  have : NeZero l := ⟨(Fact.out : l.Prime).ne_zero⟩
  obtain ⟨ζ, hζ⟩ := exists_isPrimitiveRoot_of_ne k hl
  let c : k →+* GenBr.genField B :=
    (GenBr.fracIso B L).toRingHom.comp ((algebraMap B L).comp (algebraMap k B))
  have hc : Function.Injective c := c.injective
  refine H_ptOf_eq_zero_of_C1 (GenBr.genPt B) (isC1_of_ringEquiv (GenBr.fracIso B L) (tsen k L)) l ?_
    (hζ.map_of_injective hc) m hΛ n F e
  rw [← map_natCast c]
  exact (_root_.map_ne_zero c).2 hl

end RamanujanPetersson.EtArtinVan.Ded

end

end

-- ===== S4.Def_RP_EtArtinVan_A1Ex =====
section

/-!
# S4-EtArtinVan, O3-LISSE (c): right exactness of `H²` on `A¹_k`

* `H_eq_zero_of_epi`: `H^n(X, G) = 0` for an epi `P ⟶ G` with `H^n(X, P) = 0` and `H^(n+1)(X, ker) = 0`;
* **`A1.H_add_three_eq_zero_all`**: `H^(n+3)(A¹_k, F) = 0` for every sheaf `F` (`k = k̄`, `ℓ ≠ char k`, `ℓ^m Λ = 0`);
* **`A1.H_two_eq_zero_of_epi`**: an epi `P ⟶ G` on `A¹_k` with `H²(A¹_k, P) = 0` gives `H²(A¹_k, G) = 0`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits Polynomial

noncomputable section

namespace RamanujanPetersson.EtArtinVan.Lisse

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtCompact.CurveHn

universe u

variable (k : Type) [Field k] [IsAlgClosed k] {Λ : Type} [CommRing Λ] (l : ℕ) [Fact l.Prime] (hl : (l : k) ≠ 0)
  (m : ℕ) (hΛ : ((l ^ m : ℕ) : Λ) = 0)

include hl hΛ

/-- **`H^(n+3)(A¹_k, F) = 0`** for every sheaf `F`. -/
theorem A1.H_add_three_eq_zero_all (F : EtSh Λ (Spec (CommRingCat.of k[X]))) (n : ℕ) (e : H Λ F (n + 3)) :
    e = 0 :=
  affine_H_add_three_eq_zero_all k[X] (fun y hy => gal_closed k k[X] y hy)
    (fun M e => H_genPt_eq_zero k l hl m hΛ 0 M e) (A1.isZero_R1_qt k l hl m hΛ) F n e

end RamanujanPetersson.EtArtinVan.Lisse

end

end


