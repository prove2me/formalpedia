-- Prove2me | Definitions.hex_91.hex_00.Def_RPLib_FX_EtPBCC3_016
-- name    : RPLib_FX_EtPBCC3_016
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-11-27T10:22:23.73283+00:00
-- url     : https://prove2.me/theorems/9100316c-636a-5a53-9647-fc8b14c3d51e
-- title:
--   Compactly supported étale cohomology of affine space with Tate twists, library file 016
-- statement:
--   File 016 of the library for compactly supported étale cohomology of affine space with Tate twists: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtLeray_Low`: S4-EtLeray, part 3: `R¹ N` as a cokernel, and the low-degree consequences
--   * `S4.Def_RP_EtPBC_C2_HcTr`: S4-EtPBC-C2, part 5c: `H^n_c` along an isomorphism of compactification data (FIB-TR transport)
--   * `S4.Def_RP_EtLeray_RelSh`: S4-EtLeray, part 18: relative one-row Leray for `R(g ∘ f)_! = R g_! ∘ R f_!` (D2 geometry)
--
--   **Formalization note.** One file of a library formalizing the étale cohomology with compact supports of affine space over an algebraically closed field $K$ with Tate-twisted coefficients: for $\Lambda$ a finite ring with $\ell^m \Lambda = 0$ ($\ell$ invertible in $K$) and $\Lambda(k)$ the constant sheaf $(\Lambda \otimes \mu_{\ell^m})^{\otimes k}$, $H^q_c(\mathbb{A}^{n+1}_K, \Lambda(k)) = 0$ for $q \ne 2n+2$ and $H^{2n+2}_c(\mathbb{A}^{n+1}_K, \Lambda(n+1)) \cong \Lambda$ $\Lambda$-linearly, via $R^q \mathrm{pr}_!$ of the relative affine line and induction on the dimension. It builds on the proper base change libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtPBCB_*`, `RPLib_FX_EtPBCC1_*`, `RPLib_FX_EtPBCC2_*`). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   SGA 4, Exposé XVII (P. Deligne, cohomologie à supports propres) and Exposé XVIII, 2.9 (P. Deligne, morphisme trace), Lecture Notes in Math. 305, Springer (1973); P. Deligne, SGA 4 1/2, [Arcata], Lecture Notes in Math. 569 (1977); J. S. Milne, Étale Cohomology, Princeton University Press (1980), Chapter VI

import Mathlib
import Definitions.hex_29.hex_65.Def_RPLib_FX_EtPBCC3_012

/-!
# Compactly supported étale cohomology of affine space with Tate twists, library file 016

Declarations of the formalization of compactly supported étale cohomology of affine space over an
algebraically closed field with Tate-twisted coefficients: H^q_c(A^(n+1), Λ(k)) = 0 for q ≠ 2n+2 and
H^(2n+2)_c(A^(n+1), Λ(n+1)) ≃ Λ, Λ-linearly, re-hosted declaration by declaration from the library
modules below, on top of the proper base change libraries RPLib_FX_EtPBC, RPLib_FX_EtPBCB,
RPLib_FX_EtPBCC1 and RPLib_FX_EtPBCC2. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_EtLeray_Low`: S4-EtLeray, part 3: `R¹ N` as a cokernel, and the low-degree consequences
* `S4.Def_RP_EtPBC_C2_HcTr`: S4-EtPBC-C2, part 5c: `H^n_c` along an isomorphism of compactification data (FIB-TR transport)
* `S4.Def_RP_EtLeray_RelSh`: S4-EtLeray, part 18: relative one-row Leray for `R(g ∘ f)_! = R g_! ∘ R f_!` (D2 geometry)
-/

set_option autoImplicit false

-- ===== S4.Def_RP_EtLeray_Low =====
section

/-!
# S4-EtLeray, part 3: `R¹ N` as a cokernel, and the low-degree consequences

`P` an injective resolution of `N`, `R` additive and left exact. With `Rπ := R(P⁰ → Qc P)`:
* **`r1Iso P R`**: `R¹ N ≅ coker(Rπ)` (via left homology data of `R P⁰ → R P¹ → R P²` with cycles `R(Qc P)`);
* `baseSC`: `0 → im(Rπ) → R(Qc P) → coker(Rπ) → 0` short exact;
* `imSC`: `0 → R N → R P⁰ → im(Rπ) → 0` short exact;
* **`presQ_map_shortExact`**: `R¹ N = 0` ⇒ `R(N → P⁰ → Qc P)` short exact;
* `injective_im`, **`injective_RQc`**: `R N` injective ⇒ `im(Rπ)` injective, and with `R¹ N = 0`, `R(Qc P)` injective.
-/

set_option autoImplicit false

open CategoryTheory Limits Abelian

noncomputable section

namespace RamanujanPetersson.EtLeray

universe v u v' u'

variable {C : Type u} [Category.{v} C] [Abelian C] {D : Type u'} [Category.{v'} D] [Abelian D]
variable [HasInjectiveResolutions C] {N : C} (P : InjectiveResolution N) (R : C ⥤ D) [R.Additive]
  [PreservesFiniteLimits R]

theorem lift_eq : (RdQ_isKernel P R).lift (KernelFork.ofι (S01 P R).f (S01 P R).zero) = Rπ P R := by
  apply Fork.IsLimit.hom_ext (RdQ_isKernel P R)
  refine ((RdQ_isKernel P R).fac _ WalkingParallelPair.zero).trans ?_
  change R.map (P.cocomplex.d 0 1) = R.map (cokernel.π (P.ι.f 0)) ≫ R.map (dQ P)
  rw [← R.map_comp, π_dQ]

/-- Left homology data of `R P⁰ → R P¹ → R P²` with cycles `R(Qc P)` and homology `coker(Rπ)`. -/
def h1Data : (S01 P R).LeftHomologyData where
  K := R.obj (Qc P)
  H := cokernel (Rπ P R)
  i := RdQ P R
  π := cokernel.π (Rπ P R)
  wi := RdQ_g P R
  hi := RdQ_isKernel P R
  wπ := (congrArg (fun g => g ≫ cokernel.π (Rπ P R)) (lift_eq P R)).trans (cokernel.condition _)
  hπ := CokernelCofork.isColimitOfIsColimitOfIff' (cokernelIsCokernel (Rπ P R)) _
    (fun _ φ => Iff.of_eq (congrArg (fun g => g ≫ φ = 0) (lift_eq P R).symm))

end RamanujanPetersson.EtLeray

end

end

-- ===== S4.Def_RP_EtPBC_C2_HcTr =====
section

/-! # S4-EtPBC-C2, part 5c: `H^n_c` along an isomorphism of compactification data (FIB-TR transport)

For `d : CptIso c₂ c₁` (C1): `hcTr d Λ F n : H^n_c(X₁, F) ≃+ H^n_c(X₂, eX^* F)` (`c.Hc Λ Set.univ`), built as
pull-back along `eP` followed by `cutTrIso d Λ F : eP^*(c₁.ext (cut univ F)) ≅ c₂.ext (cut univ (eX^* F))`.
With S4-EtPBC-C2's `fibBCIso c₀ gS s` this is `H^n_c` of the fibre of `c₀.baseChange gS` at a rational point.
The `HasExt` arguments are `H`'s own instance term (`H._proof_8`), so that the statement and the term carry one
instance per scheme (kernel cost: `scratch/kb/kernel_tax_raw_hasext.md`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits Abelian

noncomputable section

namespace RamanujanPetersson.EtPBC.C2

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtPBC RamanujanPetersson.EtCompact
  RamanujanPetersson.EtPBC.EtMV RamanujanPetersson.EtPBC.C1

universe u

section Tr
variable {X₂ B₂ X₁ B₁ : Scheme.{u}} {f₂ : X₂ ⟶ B₂} {f₁ : X₁ ⟶ B₁} {c₂ : Cpt f₂} {c₁ : Cpt f₁}
  (d : CptIso c₂ c₁) (Λ : Type u) [CommRing Λ]

/-- **`H^n_c` along `d : CptIso c₂ c₁`**: `H^n_c(X₁, F) ≃+ H^n_c(X₂, eX^* F)`. -/
def hcTr (F : EtSh Λ X₁) (n : ℕ) :
    c₁.Hc Λ Set.univ F n ≃+ c₂.Hc Λ Set.univ ((pull d.eX.hom Λ).obj F) n :=
  (extPullEquiv (hC := @H._proof_3 Λ _ c₁.P) (hC' := @H._proof_3 Λ _ c₂.P)
    (pull d.eP.hom Λ) (pullUnit Λ d.eP.hom).hom n
    (pull_ext_bijective (Λ := Λ) d.eP.hom (unitSh Λ c₁.P) ((c₁.ext Λ).obj (cut Λ Set.univ F)) n)).trans
  (Hiso Λ (cutTrIso d Λ F) n)

end Tr

end RamanujanPetersson.EtPBC.C2

end

end

-- ===== S4.Def_RP_EtLeray_RelSh =====
section

/-!
# S4-EtLeray, part 18: relative one-row Leray for `R(g ∘ f)_! = R g_! ∘ R f_!` (D2 geometry)

For `X := X0 ×_S Y`, `f : X ⟶ Y` the base change of `f0 : X0 ⟶ S` (computed by `c0.baseChange g`) and
`g ∘ f : X ⟶ S` (computed by `c0.prod d`), with `R^q f_! F = 0` for `q ≠ i`:
* **`relLerayIso`**: `R^(m+i)(g ∘ f)_! F ≅ R^m g_!(R^i f_! F)` (a named sheaf isomorphism);
* **`isZero_rshriek_prod_lt`**: `R^n(g ∘ f)_! F = 0` for `n < i`;
* **`hc_eq_zero_of_lt`**: `H^n_c(X, F) = 0` for `n < i`;
* the `A^(n+1) ⟶ A^n ⟶ Spec K` instances `anRelIso`, `isZero_rshriek_an_lt`, `hc_an_eq_zero_of_lt`.
-/

set_option autoImplicit false

open CategoryTheory Limits Abelian AlgebraicGeometry

noncomputable section

namespace RamanujanPetersson.EtLeray

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtPBC

universe u

section D2

variable {Λ : Type u} [CommRing Λ]
variable {S X0 Y : Scheme.{u}} {f0 : X0 ⟶ S} {g : Y ⟶ S} (c0 : Cpt f0) (d : Cpt g)
variable {K : Type u} [Field K] (gZ : d.Z ⟶ Spec (CommRingCat.of K)) [LocallyOfFiniteType gZ]
  (hP : ∀ x : d.Z, IsClosed ({x} : Set d.Z) → x ∉ Set.range d.j → PBCGood Λ (prZ c0 d) (geomPtAt x))
  (F : EtSh Λ (pullback f0 g)) (i : ℕ)
  (hF : ∀ q : ℕ, q ≠ i → IsZero (((c0.baseChange g).Rshriek Λ q).obj F))

/-- `R^n(π ≫ fbar_d)_* ≅ R^n(π_* ⋙ fbar_d*)`. -/
def rderPrIso (n : ℕ) : (push (c0.prod d).fbar Λ).rightDerived n ≅
    (push (prodPr c0 d) Λ ⋙ push d.fbar Λ).rightDerived n :=
  rderIso (pushCompIso Λ (prodPr c0 d) d.fbar).symm n

end D2

section An

end An

end RamanujanPetersson.EtLeray

end

end


