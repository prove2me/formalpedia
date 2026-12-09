-- Prove2me | Definitions.hex_93.hex_c4.Def_RPLib_FX_EtArtinVan_024
-- name    : RPLib_FX_EtArtinVan_024
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-09T06:53:06.033379+00:00
-- url     : https://prove2.me/theorems/93c4f127-a110-5d5d-b03c-478d73c8c0d3
-- title:
--   Artin vanishing for lisse étale sheaves on the affine line, library file 024
-- statement:
--   File 024 of the library for Artin vanishing of lisse étale sheaves on the affine line: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtCompact_GenPt`: S4-EtCompact, part 39: `H^(n+2)` of `C₁` points and of the generic point of `A¹` (CC2d)
--   * `S4.Def_RP_EtCompact_R2Gen`: S4-EtCompact, A4: `R²g_* = 0` out of a `C₁` field point (hypothesis `hR` of `R1Gen.H_push_gen_eq_zero`)
--   * `S4.Def_RP_EtCompact_R1Gen`: S4-EtCompact, B1: `R¹g_* N` has vanishing generic stalk, hence no higher cohomology on a curve
--   * `S4.Def_RP_EtArtinVan_H2Ded`: S4-EtArtinVan, DED-GLS part 4: `H²(Spec A, Λ) = 0` under `KumUnif A d`
--
--   **Formalization note.** One file of a library formalizing the vanishing $H^n(\mathbb{A}^1_k, G) = 0$ for $n \ge 2$ and $G$ a lisse étale sheaf of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`; `IsLisse`; $H^n = \operatorname{Ext}^n(\Lambda_X, G)$), $k$ an algebraic closure of a finite field and $\ell^m \Lambda = 0$ with $\ell$ invertible in $k$: Galois covers and the sheaves $F_V$ attached to representations, cohomology of finite étale pushforwards, $H^2(\operatorname{Spec} B, \Lambda) = 0$ for Dedekind $B$ with $\ell$-divisible class group, and the $\ell$-divisibility of the class group of the integral closure of $k[X]$ in a finite separable extension of $k(X)$. It builds on the curve and Jacobian libraries (`RPLib_F2_*`, `RPLib_FX_GOSC_*`). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   M. Artin, A. Grothendieck, J.-L. Verdier, SGA 4, Exposé X (cohomological dimension of curves), Lecture Notes in Math. 305, Springer (1973); SGA 4 1/2, Arcata (cohomology of curves); E. Freitag, R. Kiehl, Étale Cohomology and the Weil Conjecture, Springer (1988), Chapter I

import Mathlib
import Definitions.hex_52.hex_68.Def_RPLib_FX_EtArtinVan_023

/-!
# Artin vanishing for lisse étale sheaves on the affine line, library file 024

Declarations of the formalization of H^n(A^1_k, G) = 0 (n >= 2) for lisse étale sheaves G of Λ-modules
on the affine line over an algebraic closure k of a finite field (l^m Λ = 0, l invertible in k): Galois
covers and induced sheaves F_V, finite étale pushforward, H^2 of Dedekind schemes with l-divisible class
group, and the l-divisibility of class groups of integral closures of k[X], re-hosted declaration by
declaration from the library modules below, on top of the curve and Jacobian libraries RPLib_F2_* and
RPLib_FX_GOSC_*. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_EtCompact_GenPt`: S4-EtCompact, part 39: `H^(n+2)` of `C₁` points and of the generic point of `A¹` (CC2d)
* `S4.Def_RP_EtCompact_R2Gen`: S4-EtCompact, A4: `R²g_* = 0` out of a `C₁` field point (hypothesis `hR` of `R1Gen.H_push_gen_eq_zero`)
* `S4.Def_RP_EtCompact_R1Gen`: S4-EtCompact, B1: `R¹g_* N` has vanishing generic stalk, hence no higher cohomology on a curve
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

variable {X : Scheme.{u}} (x0 : X) [IsIso (X.fromSpecResidueField x0)] {Λ : Type u} [CommRing Λ]

/-- **`H^(n+2)(Spec κ, F) = 0`** for a `C₁` field `κ` with a primitive `ℓ`-th root of unity, `ℓ^m = 0` in `Λ`. -/
theorem pt_H_eq_zero_of_C1 (hC1 : IsC1 (X.residueField x0)) (l : ℕ) [Fact l.Prime]
    (hl : (l : X.residueField x0) ≠ 0) {ζ : X.residueField x0} (hζ : IsPrimitiveRoot ζ l) (m : ℕ)
    (hΛ : ((l ^ m : ℕ) : Λ) = 0) (n : ℕ) (F : EtSh Λ X) (e : H Λ F (n + 2)) : e = 0 :=
  pt_H_eq_zero_of_hypL x0 l (hypL_gal _ hC1 l hl hζ) m hΛ n F e

end Point

section Generic

end Generic

end RamanujanPetersson.EtCompact

end

end

-- ===== S4.Def_RP_EtCompact_R2Gen =====
section

/-!
# S4-EtCompact, A4: `R²g_* = 0` out of a `C₁` field point (hypothesis `hR` of `R1Gen.H_push_gen_eq_zero`)

`Y ≅ Spec κ(y0)`, `g : Y ⟶ Z` any morphism, `HypL ℓ (Gal y0)`, `ℓ^k = 0` in `Λ`.

* `exists_open_stab`, `stab`, `stab_isOpen`: stabilisers of fibre points are open subgroups of `Gal y0`;
* **`app_surjective`**: `I(W) → (I/Qt M)(W)` is surjective for every étale `W → Y` (lift the germs with
  `PtSub.lift_fixed_sub` + `PtSub.coboundary_of_coker_sub` for `H = stab a`, glue with
  `GalLift.exists_lift_of_fixed`), i.e. `H¹(W, Qt M) = 0`;
* **`isZero_R1_qt`**: `R¹g_*(Qt M) = 0` (`≅ R²g_* M`): `g_*` of `I → I/Qt M` is surjective on sections;
* **`isZero_R1_qt_of_C1`**: the same at `Spec κ(y)` for a `C₁` residue field with a primitive `ℓ`-th root of 1.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits Opposite Topology

noncomputable section

namespace RamanujanPetersson.EtCompact.R2Gen

open RamanujanPetersson.EtSheaves RamanujanPetersson.CdOne RamanujanPetersson.EtCompact RamanujanPetersson.Tsen

universe u

section Stab

end Stab

section Field

end Field

/-- **`R²g_* = 0` out of `Spec κ(y)`** for a `C₁` residue field with a primitive `ℓ`-th root of unity. -/
theorem isZero_R1_qt_of_C1 {Y : Scheme.{u}} (y : Y) {Λ : Type u} [CommRing Λ] (hC1 : IsC1 (Y.residueField y))
    (l : ℕ) [Fact l.Prime] (hl : (l : Y.residueField y) ≠ 0) {ζ : Y.residueField y} (hζ : IsPrimitiveRoot ζ l)
    (m : ℕ) (hΛ : ((l ^ m : ℕ) : Λ) = 0) {Z : Scheme.{u}} (g : Spec (Y.residueField y) ⟶ Z)
    (M : EtSh Λ (Spec (Y.residueField y))) : IsZero (R1 g Λ (Qt Λ M)) := by
  let φ := (ptResidueIso y).commRingCatIsoToRingEquiv
  refine isZero_R1_qt (ptOf y) g l (hypL_gal _ (isC1_of_ringEquiv φ hC1) l ?_ (hζ.map_of_injective φ.injective))
    m hΛ M
  rw [← map_natCast φ]
  exact (_root_.map_ne_zero φ).2 hl

end RamanujanPetersson.EtCompact.R2Gen

end

end

-- ===== S4.Def_RP_EtCompact_R1Gen =====
section

/-!
# S4-EtCompact, B1: `R¹g_* N` has vanishing generic stalk, hence no higher cohomology on a curve

`A` a noetherian integrally closed domain of dimension `≤ 1`, `g = gen A : Spec κ(η) ⟶ Spec A`.

* **`isZero_R1_gen`**: the stalk of `R¹g_* N` at `η` vanishes (`GenStalk.epi_push` + `GPtIso.isZero_stalk_cokernel`);
* `eq_genPt`: the only non-closed point of `Spec A` is `η`; `hF_R1`;
* **`H_R1_eq_zero`**: `H^(n+1)(Spec A, R¹g_* N) = 0` when the closed points have trivial Galois groups
  (`Cech.H_eq_zero_of_closed`);
* **`H_push_gen_eq_zero`**: `H^(n+3)(Spec A, g_* N) = 0` given `H²(η, -) = 0` and `R²g_* = 0`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

namespace RamanujanPetersson.EtCompact.R1Gen

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact.GenFrac

variable {A : Type} [CommRing A] [IsDomain A] {Λ : Type} [CommRing Λ]

/-- **`H^(n+3)(Spec A, g_* N) = 0`** given `H²(η, -) = 0` and `R²g_* = 0`. -/
theorem H_push_gen_eq_zero [IsNoetherianRing A] [IsIntegrallyClosed A] [Ring.KrullDimLE 1 A]
    (hG : ∀ y : Spec (CommRingCat.of A), IsClosed ({y} : Set (Spec (CommRingCat.of A))) → Subsingleton (Gal y))
    (hη : ∀ (M : EtSh Λ (Spec ((Spec (CommRingCat.of A)).residueField (GenBr.genPt A)))) (e : H Λ M 2), e = 0)
    (hR : ∀ M : EtSh Λ (Spec ((Spec (CommRingCat.of A)).residueField (GenBr.genPt A))),
      IsZero (R1 (gen A) Λ (Qt Λ M)))
    (N : EtSh Λ (Spec ((Spec (CommRingCat.of A)).residueField (GenBr.genPt A)))) (n : ℕ)
    (e : H Λ ((push (gen A) Λ).obj N) (n + 3)) : e = 0 :=
  H_push_eq_zero_of_R1 hη hR n N (H_R1_eq_zero hG N n) e

end RamanujanPetersson.EtCompact.R1Gen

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

/-- **Every `b : Λ ⟶ C` lifts** through `c` (`KumUnif A d` in place of a PID). -/
theorem lift_all' {Ns I Q : EtSh Λ (Spec ((Spec (CommRingCat.of A)).residueField (GenBr.genPt A)))}
    {ι : Ns ⟶ I} {p : I ⟶ Q}
    (hex : ∀ y, (((geomPtAt (x0 A)).stalkF Λ).map p).hom y = 0 →
      ∃ x, (((geomPtAt (x0 A)).stalkF Λ).map ι).hom x = y)
    (hN : ∀ (σ : Gal (x0 A)) (v : stalk Λ Ns (x0 A)), galRep Λ Ns (x0 A) σ v = v)
    [Injective I] [Mono ι] [Epi p] (hιp : ι ≫ p = 0)
    {d : ℕ} [NeZero d] (hdA : IsUnit (d : A)) (hK : KumUnif A d) {ζ : SeparableClosure (κ0 A)} (hζ : IsPrimitiveRoot ζ d)
    (hζG : ∀ σ : Gal (x0 A), σ ζ = ζ) (hd : ∀ v : stalk Λ Ns (x0 A), d • v = 0)
    {C : EtSh Λ (Spec (CommRingCat.of A))} (c : (push (gen A) Λ).obj Q ⟶ C) [Epi c]
    (hc : (push (gen A) Λ).map p ≫ c = 0) (b : unitSh Λ (Spec (CommRingCat.of A)) ⟶ C) :
    ∃ a : unitSh Λ (Spec (CommRingCat.of A)) ⟶ (push (gen A) Λ).obj Q, a ≫ c = b := by
  have key : ∀ Z : TopologicalSpace.Closeds (Spec (CommRingCat.of A)),
      ∀ b : unitSh Λ (Spec (CommRingCat.of A)) ⟶ C, (Supp.Good A b)ᶜ ⊆ (Z : Set (Spec (CommRingCat.of A))) →
        ∃ a : unitSh Λ (Spec (CommRingCat.of A)) ⟶ (push (gen A) Λ).obj Q, a ≫ c = b := by
    intro Z
    refine WellFoundedLT.induction (motive := fun Z : TopologicalSpace.Closeds (Spec (CommRingCat.of A)) =>
      ∀ b : unitSh Λ (Spec (CommRingCat.of A)) ⟶ C, (Supp.Good A b)ᶜ ⊆ (Z : Set (Spec (CommRingCat.of A))) →
        ∃ a : unitSh Λ (Spec (CommRingCat.of A)) ⟶ (push (gen A) Λ).obj Q, a ≫ c = b) Z ?_
    intro Z ih b hb
    by_cases hZ : ∀ y, y ∈ Supp.Good A b
    · exact ⟨0, by rw [zero_comp]; exact (Supp.eq_zero_of b hZ).symm⟩
    simp only [not_forall] at hZ
    obtain ⟨x, hxb⟩ := hZ
    have hx0 : x.asIdeal ≠ ⊥ := fun h => hxb (Step.gen_good hex hN hdA hζ hζG hd c hc b x h)
    obtain ⟨π, hπx, hπy⟩ := hK x hx0
    have hπ : π ≠ 0 := by
      rintro rfl
      obtain ⟨-, s, hs, hsx⟩ := hπx
      have hs0 : s ≠ 0 := fun h => hs (h ▸ x.asIdeal.zero_mem)
      refine hx0 (eq_bot_iff.2 fun a ha => ?_)
      have h1 := hsx a ha
      rw [Ideal.span_singleton_eq_bot.2 rfl, Ideal.mem_bot] at h1
      exact (Ideal.mem_bot).2 ((mul_eq_zero.1 h1).resolve_left hs0)
    obtain ⟨a, hxa, hga⟩ := exists_step' hex hN hιp hdA hζ hζG hd c hc b x π hπ hπx
    have hsub : (Supp.Good A (b - a ≫ c))ᶜ ⊆ (Supp.Good A b)ᶜ \ {x} := by
      intro y hy
      by_cases hyx : y = x
      · subst hyx
        exact absurd hxa hy
      · exact ⟨fun hyb => hy (KCe.good_sub b (a ≫ c) hyb (hga y (hπy y hyx))), hyx⟩
    have hlt : (⟨(Supp.Good A (b - a ≫ c))ᶜ, (Supp.isOpen_good A _).isClosed_compl⟩ :
        TopologicalSpace.Closeds (Spec (CommRingCat.of A))) < Z :=
      SetLike.lt_iff_le_and_exists.2 ⟨fun y hy => hb (hsub hy).1, x, hb hxb, fun h => h hxa⟩
    obtain ⟨a', ha'⟩ := ih _ hlt (b - a ≫ c) fun y hy => hy
    exact ⟨a' + a, by rw [Preadditive.add_comp, ha', sub_add_cancel]⟩
  exact key ⊤ b (by simp)

end Lift

end RamanujanPetersson.EtArtinVan.Ded

end

end


