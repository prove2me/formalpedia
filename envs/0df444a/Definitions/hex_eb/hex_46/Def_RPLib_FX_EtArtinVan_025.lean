-- Prove2me | Definitions.hex_eb.hex_46.Def_RPLib_FX_EtArtinVan_025
-- name    : RPLib_FX_EtArtinVan_025
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-09T06:55:36.235202+00:00
-- url     : https://prove2.me/theorems/eb46fa93-c87d-5ab2-aae2-f35cbc361280
-- title:
--   Artin vanishing for lisse étale sheaves on the affine line, library file 025
-- statement:
--   File 025 of the library for Artin vanishing of lisse étale sheaves on the affine line: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtCompact_GenPt`: S4-EtCompact, part 39: `H^(n+2)` of `C₁` points and of the generic point of `A¹` (CC2d)
--   * `S4.Def_RP_EtCompact_CurveHn`: S4-EtCompact, A5: `H^(n+3) = 0` on `A¹`, `G_m` and `P¹` over an algebraically closed field (O8c, rest)
--   * `S4.Def_RP_EtCompact_CurveAll`: S4-EtCompact, D2 (O7, curve part): `H^(n+3) = 0` on `A¹`, `G_m` for every sheaf; `H^(n+4)(P¹, -) = 0`
--   * `S4.Def_RP_EtArtinVan_H2Ded`: S4-EtArtinVan, DED-GLS part 4: `H²(Spec A, Λ) = 0` under `KumUnif A d`
--
--   **Formalization note.** One file of a library formalizing the vanishing $H^n(\mathbb{A}^1_k, G) = 0$ for $n \ge 2$ and $G$ a lisse étale sheaf of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`; `IsLisse`; $H^n = \operatorname{Ext}^n(\Lambda_X, G)$), $k$ an algebraic closure of a finite field and $\ell^m \Lambda = 0$ with $\ell$ invertible in $k$: Galois covers and the sheaves $F_V$ attached to representations, cohomology of finite étale pushforwards, $H^2(\operatorname{Spec} B, \Lambda) = 0$ for Dedekind $B$ with $\ell$-divisible class group, and the $\ell$-divisibility of the class group of the integral closure of $k[X]$ in a finite separable extension of $k(X)$. It builds on the curve and Jacobian libraries (`RPLib_F2_*`, `RPLib_FX_GOSC_*`). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   M. Artin, A. Grothendieck, J.-L. Verdier, SGA 4, Exposé X (cohomological dimension of curves), Lecture Notes in Math. 305, Springer (1973); SGA 4 1/2, Arcata (cohomology of curves); E. Freitag, R. Kiehl, Étale Cohomology and the Weil Conjecture, Springer (1988), Chapter I

import Mathlib
import Definitions.hex_93.hex_c4.Def_RPLib_FX_EtArtinVan_024

/-!
# Artin vanishing for lisse étale sheaves on the affine line, library file 025

Declarations of the formalization of H^n(A^1_k, G) = 0 (n >= 2) for lisse étale sheaves G of Λ-modules
on the affine line over an algebraic closure k of a finite field (l^m Λ = 0, l invertible in k): Galois
covers and induced sheaves F_V, finite étale pushforward, H^2 of Dedekind schemes with l-divisible class
group, and the l-divisibility of class groups of integral closures of k[X], re-hosted declaration by
declaration from the library modules below, on top of the curve and Jacobian libraries RPLib_F2_* and
RPLib_FX_GOSC_*. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_EtCompact_GenPt`: S4-EtCompact, part 39: `H^(n+2)` of `C₁` points and of the generic point of `A¹` (CC2d)
* `S4.Def_RP_EtCompact_CurveHn`: S4-EtCompact, A5: `H^(n+3) = 0` on `A¹`, `G_m` and `P¹` over an algebraically closed field (O8c, rest)
* `S4.Def_RP_EtCompact_CurveAll`: S4-EtCompact, D2 (O7, curve part): `H^(n+3) = 0` on `A¹`, `G_m` for every sheaf; `H^(n+4)(P¹, -) = 0`
* `S4.Def_RP_EtArtinVan_H2Ded`: S4-EtArtinVan, DED-GLS part 4: `H²(Spec A, Λ) = 0` under `KumUnif A d`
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

/-- **`H^(n+2)(Spec κ(y), F) = 0`** when `κ(y)` is `C₁` with a primitive `ℓ`-th root of unity. -/
theorem H_ptOf_eq_zero_of_C1 {Y : Scheme.{u}} (y : Y) {Λ : Type u} [CommRing Λ] (hC1 : IsC1 (Y.residueField y))
    (l : ℕ) [Fact l.Prime] (hl : (l : Y.residueField y) ≠ 0) {ζ : Y.residueField y} (hζ : IsPrimitiveRoot ζ l)
    (m : ℕ) (hΛ : ((l ^ m : ℕ) : Λ) = 0) (n : ℕ) (F : EtSh Λ (Spec (Y.residueField y))) (e : H Λ F (n + 2)) :
    e = 0 := by
  let φ := (ptResidueIso y).commRingCatIsoToRingEquiv
  refine pt_H_eq_zero_of_C1 (ptOf y) (isC1_of_ringEquiv φ hC1) l ?_ (hζ.map_of_injective φ.injective) m hΛ n F e
  rw [← map_natCast φ]
  exact (_root_.map_ne_zero φ).2 hl

section Generic

end Generic

end RamanujanPetersson.EtCompact

end

end

-- ===== S4.Def_RP_EtCompact_CurveHn =====
section

/-!
# S4-EtCompact, A5: `H^(n+3) = 0` on `A¹`, `G_m` and `P¹` over an algebraically closed field (O8c, rest)

* `gal_closed`: closed points of a finite type `k`-algebra (`k` algebraically closed) have trivial Galois groups
  (Mathlib `residueFieldIsoBase`);
* **`H_add_three_eq_zero`**: `H^(n+3)(Spec A, Λ) = 0` for a noetherian integrally closed domain of dimension `≤ 1`
  with `H²(η, -) = 0`, `R²g_* = 0` and Galois-trivial closed points (`R1Gen.H_push_gen_eq_zero` +
  `SgUnit.unitIsoPush`);
* **`A1.H_add_three_eq_zero`**, **`Gm.H_add_three_eq_zero`**: the hypotheses hold for `k[X]`, `k[X]_X` (Tsen +
  `R2Gen.isZero_R1_qt_of_C1`);
* **`P1.H_add_three_eq_zero`**: `H^(n+3)(P¹, Λ) = 0` (`P1.subsingleton_h_add_three`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits Opposite Polynomial

noncomputable section

namespace RamanujanPetersson.EtCompact.CurveHn

open RamanujanPetersson.EtSheaves RamanujanPetersson.CdOne RamanujanPetersson.EtCompact RamanujanPetersson.Tsen
  RamanujanPetersson.EtCompact.GenFrac

section Closed

end Closed

section Curves

variable (k : Type) [Field k] [IsAlgClosed k] {Λ : Type} [CommRing Λ] (l : ℕ) [Fact l.Prime] (hl : (l : k) ≠ 0)
  (m : ℕ) (hΛ : ((l ^ m : ℕ) : Λ) = 0)

include hl hΛ

/-- `R²g_* = 0` at the generic point of `A¹`. -/
theorem A1.isZero_R1_qt (M : EtSh Λ (Spec ((Spec (CommRingCat.of k[X])).residueField (GenBr.genPt k[X])))) :
    IsZero (R1 (gen k[X]) Λ (Qt Λ M)) := by
  have : NeZero l := ⟨(Fact.out : l.Prime).ne_zero⟩
  obtain ⟨ζ, hζ⟩ := exists_isPrimitiveRoot_of_ne k hl
  refine R2Gen.isZero_R1_qt_of_C1 (GenBr.genPt k[X]) (isC1_genField_polynomial k) l ?_
    (hζ.map_of_injective (genConst_injective k)) m hΛ (gen k[X]) M
  rw [← map_natCast (genConst k)]
  exact (_root_.map_ne_zero (genConst k)).2 hl

end Curves

end RamanujanPetersson.EtCompact.CurveHn

end

end

-- ===== S4.Def_RP_EtCompact_CurveAll =====
section

/-!
# S4-EtCompact, D2 (O7, curve part): `H^(n+3) = 0` on `A¹`, `G_m` for every sheaf; `H^(n+4)(P¹, -) = 0`

* `s1`, `s2`, **`ext_eq_zero_of_map`**: for `φ : F ⟶ G` with `Ext^(n+2)(A, ker φ) = Ext^(n+1)(A, coker φ) =
  Ext^(n+2)(A, G) = 0`, `Ext^(n+2)(A, F) = 0` (`0 → ker φ → F → im φ → 0`, `0 → im φ → G → coker φ → 0`);
* **`affine_H_add_three_eq_zero_all`**: `H^(n+3)(Spec A, F) = 0` for EVERY `F` (`A` noetherian integrally closed of
  dimension `≤ 1`, `H²(η, -) = 0`, `R²g_* = 0`, Galois-trivial closed points): `u = η_F : F ⟶ g_* g^* F` has kernel
  and cokernel supported on closed points (`GenUnit`), which are acyclic (`Cech.H_eq_zero_of_closed`);
* **`A1.H_add_three_eq_zero_all`**, **`Gm.H_add_three_eq_zero_all`** (`k = k̄`, `ℓ ≠ char k`, `ℓ^m Λ = 0`);
* **`P1.H_add_four_eq_zero_all`**: `H^(n+4)(P¹, G) = 0` for every `G` (Mayer-Vietoris).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits Opposite Polynomial

noncomputable section

namespace RamanujanPetersson.EtCompact.CurveHn

open RamanujanPetersson.EtSheaves RamanujanPetersson.CdOne RamanujanPetersson.EtCompact RamanujanPetersson.Tsen
  RamanujanPetersson.EtCompact.GenFrac

universe u

section Devissage

universe w v

end Devissage

/-- **`H^(n+3)(Spec A, F) = 0` for every sheaf `F`.** -/
theorem affine_H_add_three_eq_zero_all (A : Type) [CommRing A] [IsDomain A] [IsNoetherianRing A] [IsIntegrallyClosed A]
    [Ring.KrullDimLE 1 A] {Λ : Type} [CommRing Λ]
    (hG : ∀ y : Spec (CommRingCat.of A), IsClosed ({y} : Set (Spec (CommRingCat.of A))) → Subsingleton (Gal y))
    (hη : ∀ (M : EtSh Λ (Spec ((Spec (CommRingCat.of A)).residueField (GenBr.genPt A)))) (e : H Λ M 2), e = 0)
    (hR : ∀ M : EtSh Λ (Spec ((Spec (CommRingCat.of A)).residueField (GenBr.genPt A))),
      IsZero (R1 (gen A) Λ (Qt Λ M)))
    (F : EtSh Λ (Spec (CommRingCat.of A))) (n : ℕ) (e : H Λ F (n + 3)) : e = 0 := by
  refine ext_eq_zero_of_map ((pullAdj (gen A) Λ).unit.app F) (unitSh Λ _) (n + 1) (fun e' => ?_) (fun e' => ?_)
    (fun e' => R1Gen.H_push_gen_eq_zero hG hη hR _ n e') e
  · refine Cech.H_eq_zero_of_closed _ (fun y hy => ?_) hG (n + 2) e'
    obtain rfl := R1Gen.eq_genPt y hy
    exact GenUnit.isZero_stalk_kernel_unit F
  · refine Cech.H_eq_zero_of_closed _ (fun y hy => ?_) hG (n + 1) e'
    obtain rfl := R1Gen.eq_genPt y hy
    exact GenUnit.isZero_stalk_cokernel_unit F

section Curves

end Curves

end RamanujanPetersson.EtCompact.CurveHn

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

variable {A : Type} [CommRing A] [IsDomain A] [IsIntegrallyClosed A] [IsNoetherianRing A]
  {Λ : Type} [CommRing Λ]

/-- **The hypothesis `hs` of `H_push_two_eq_zero'`** under `KumUnif A d`. -/
theorem hs_gen' (N : EtSh Λ (Spec ((Spec (CommRingCat.of A)).residueField (GenBr.genPt A))))
    (hN : ∀ (σ : Gal (x0 A)) (v : stalk Λ N (x0 A)), galRep Λ N (x0 A) σ v = v)
    {d : ℕ} [NeZero d] (hdA : IsUnit (d : A)) (hK : KumUnif A d) {ζ : SeparableClosure (κ0 A)} (hζ : IsPrimitiveRoot ζ d)
    (hζG : ∀ σ : Gal (x0 A), σ ζ = ζ) (hd : ∀ v : stalk Λ N (x0 A), d • v = 0)
    (b : unitSh Λ (Spec (CommRingCat.of A)) ⟶ R1 (gen A) Λ N) :
    ∃ a : unitSh Λ (Spec (CommRingCat.of A)) ⟶ (push (gen A) Λ).obj (Qt Λ N),
      a ≫ cokernel.π (LerayG.pushπ (push (gen A) Λ) N) = b := by
  have hS := (ShortComplex.exact_cokernel (Injective.ι N)).map ((geomPtAt (x0 A)).stalkF Λ)
  rw [ShortComplex.moduleCat_exact_iff] at hS
  exact lift_all' (ι := Injective.ι N) (p := cokernel.π (Injective.ι N)) (fun y hy => hS y hy) hN
    (cokernel.condition _) hdA hK hζ hζG hd (cokernel.π (LerayG.pushπ (push (gen A) Λ) N)) (cokernel.condition _) b

end Lift

end RamanujanPetersson.EtArtinVan.Ded

end

end


