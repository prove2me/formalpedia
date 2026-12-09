-- Prove2me | Definitions.hex_c7.hex_7d.Def_RPLib_FX_EtArtinVan_009
-- name    : RPLib_FX_EtArtinVan_009
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-09T05:44:18.43404+00:00
-- url     : https://prove2.me/theorems/c77d9c83-5873-5943-aecb-e9afd6e4453f
-- title:
--   Artin vanishing for lisse étale sheaves on the affine line, library file 009
-- statement:
--   File 009 of the library for Artin vanishing of lisse étale sheaves on the affine line: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtSheaves_Const`: S4-EtSheaves, part 3: constant, locally constant and lisse etale sheaves
--   * `S4.Def_RP_EtSheaves_PullComp`: S4-EtSheaves, part 4: pullback along a composite; pullback preserves (locally) constant sheaves
--   * `S4.Def_RP_EtSheaves_GalEt`: S4-EtSheaves, part O10d-1: Galois covers with trivial inertia are etale (Chase-Harrison-Rosenberg)
--   * `S4.Def_RP_EtSheaves_FV`: S4-EtSheaves, part O10d-2(ii): the sheaf `F_V` of a representation of a Galois group
--   * `S4.Def_RP_EtSheaves_Faith`: S4-EtSheaves, part 33 (O10a): the stalk functor is faithful on lisse sheaves over a connected base
--   * `S4.Def_RP_EtSheaves_GalAct`: S4-EtSheaves, part 23: the Galois action on stalks
--   * `S4.Def_RP_EtSheaves_GenBr`: S4-EtSheaves, part O10b: the generic Galois group maps onto `π₁(Spec A)`
--   * `S4.Def_RP_PicDescent_E4`: S4-PicDescent, part E4 (review R6): function fields whose full constant field is `F_(q^d)`
--   * `S4.Def_RP_EtCompact_ExtAdj`: S4-EtCompact, part 1: `Ext` along an adjunction
--   * `S4.Def_RP_EtCompact_Exact`: S4-EtCompact, part 2: exactness of `f^*`, `i_*` (closed) and `j_!` (open)
--   * `S4.Def_RP_EtCompact_GenFrac`: S4-EtCompact, part 49: the generic point as an `A`-algebra (F4c of plan v5)
--   * `S4.Def_RP_EtSheaves_Trans`: S4-EtSheaves, O10f part a: lifts of `geomPtAt x` with the same centre differ by a Galois element
--   * `S4.Def_RP_EtSheaves_ChartSch`: S4-EtSheaves, O10f part e2: charts for lisse sheaves on `Spec A`
--   * `S4.Def_RP_EtCompact_SgUnit`: S4-EtCompact, part 42: `Λ_U ≅ g_*Λ_η` at the generic point (K5)
--   * `S4.Def_RP_EtSheaves_UnramMain`: S4-EtSheaves, O10c part 5: the generic Galois representation of a lisse sheaf is unramified
--   * `S4.Def_RP_EtCompact_CechH`: S4-EtCompact: Cech complexes with extra codegeneracies; fibres of Cech nerves (O8c (B), file C1)
--   * `S4.Def_RP_EtCompact_God`: S4-EtCompact: the god sheaf of an etale sheaf (O8c (B), file C2b)
--   * `S4.Def_RP_EtCompact_CartanA`: S4-EtCompact: Cartan's lemma, sections part (O8c (B), file C5a)
--   * `S4.Def_RP_EtCompact_Germ`: S4-EtCompact: germs at the points `geomPtAt x` (O8c (B), file C6a)
--   * `S4.Def_RP_EtCompact_CoInd`: S4-EtCompact, A1: co-induction from an open subgroup (group layer for `R²g_* = 0`)
--   * `S4.Def_RP_EtCompact_RepExt`: S4-EtCompact, O9b part 2: extensions of `Λ` by a representation and 1-cocycles (pure algebra)
--   * `S4.Def_RP_EtCompact_Ext1`: S4-EtCompact, O9b part 1: `Ext¹` classes and extensions (any abelian category)
--   * `S4.Def_RP_EtSheaves_FVMap`: S4-EtSheaves, part O10e(ii): `V ↦ F_V` is a functor, compatible with the stalk isomorphisms
--   * `S4.Def_RP_EtCompact_KumDec`: S4-EtCompact, part 46: every finite-image Galois character is a sum of Kummer characters (F3 of plan v5)
--   * `S4.Def_RP_EtCompact_FixFld`: S4-EtCompact, part 47: elements fixed by the stabiliser of an embedding (F4a of plan v5)
--   * `S4.Def_RP_EtCompact_FibMk`: S4-EtCompact, B1b: fibre points from embeddings, and finite fixing sets
--   * `S4.Def_RP_EtCompact_GPtIso`: S4-EtCompact, B1d: isomorphic geometric points, and the generic point through `g`
--   * `S4.Def_RP_EtCompact_Shrink`: S4-EtCompact: shrinking a neighbourhood of a germ (O8c (B), file C6c1)
--   * `S4.Def_RP_EtCompact_GenUnit`: S4-EtCompact, D1: the unit `F ⟶ g_* g^* F` is an isomorphism at the generic point
--   * `S4.Def_RP_EtArtinVan_Desc1`: S4-EtArtinVan, part `Desc1`: a finite extension of `k(X)` descends to a finite field of constants
--
--   **Formalization note.** One file of a library formalizing the vanishing $H^n(\mathbb{A}^1_k, G) = 0$ for $n \ge 2$ and $G$ a lisse étale sheaf of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`; `IsLisse`; $H^n = \operatorname{Ext}^n(\Lambda_X, G)$), $k$ an algebraic closure of a finite field and $\ell^m \Lambda = 0$ with $\ell$ invertible in $k$: Galois covers and the sheaves $F_V$ attached to representations, cohomology of finite étale pushforwards, $H^2(\operatorname{Spec} B, \Lambda) = 0$ for Dedekind $B$ with $\ell$-divisible class group, and the $\ell$-divisibility of the class group of the integral closure of $k[X]$ in a finite separable extension of $k(X)$. It builds on the curve and Jacobian libraries (`RPLib_F2_*`, `RPLib_FX_GOSC_*`). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   M. Artin, A. Grothendieck, J.-L. Verdier, SGA 4, Exposé X (cohomological dimension of curves), Lecture Notes in Math. 305, Springer (1973); SGA 4 1/2, Arcata (cohomology of curves); E. Freitag, R. Kiehl, Étale Cohomology and the Weil Conjecture, Springer (1988), Chapter I

import Mathlib
import Definitions.hex_f3.hex_1d.Def_RPLib_FX_EtArtinVan_007

/-!
# Artin vanishing for lisse étale sheaves on the affine line, library file 009

Declarations of the formalization of H^n(A^1_k, G) = 0 (n >= 2) for lisse étale sheaves G of Λ-modules
on the affine line over an algebraic closure k of a finite field (l^m Λ = 0, l invertible in k): Galois
covers and induced sheaves F_V, finite étale pushforward, H^2 of Dedekind schemes with l-divisible class
group, and the l-divisibility of class groups of integral closures of k[X], re-hosted declaration by
declaration from the library modules below, on top of the curve and Jacobian libraries RPLib_F2_* and
RPLib_FX_GOSC_*. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_EtSheaves_Const`: S4-EtSheaves, part 3: constant, locally constant and lisse etale sheaves
* `S4.Def_RP_EtSheaves_PullComp`: S4-EtSheaves, part 4: pullback along a composite; pullback preserves (locally) constant sheaves
* `S4.Def_RP_EtSheaves_GalEt`: S4-EtSheaves, part O10d-1: Galois covers with trivial inertia are etale (Chase-Harrison-Rosenberg)
* `S4.Def_RP_EtSheaves_FV`: S4-EtSheaves, part O10d-2(ii): the sheaf `F_V` of a representation of a Galois group
* `S4.Def_RP_EtSheaves_Faith`: S4-EtSheaves, part 33 (O10a): the stalk functor is faithful on lisse sheaves over a connected base
* `S4.Def_RP_EtSheaves_GalAct`: S4-EtSheaves, part 23: the Galois action on stalks
* `S4.Def_RP_EtSheaves_GenBr`: S4-EtSheaves, part O10b: the generic Galois group maps onto `π₁(Spec A)`
* `S4.Def_RP_PicDescent_E4`: S4-PicDescent, part E4 (review R6): function fields whose full constant field is `F_(q^d)`
* `S4.Def_RP_EtCompact_ExtAdj`: S4-EtCompact, part 1: `Ext` along an adjunction
* `S4.Def_RP_EtCompact_Exact`: S4-EtCompact, part 2: exactness of `f^*`, `i_*` (closed) and `j_!` (open)
* `S4.Def_RP_EtCompact_GenFrac`: S4-EtCompact, part 49: the generic point as an `A`-algebra (F4c of plan v5)
* `S4.Def_RP_EtSheaves_Trans`: S4-EtSheaves, O10f part a: lifts of `geomPtAt x` with the same centre differ by a Galois element
* `S4.Def_RP_EtSheaves_ChartSch`: S4-EtSheaves, O10f part e2: charts for lisse sheaves on `Spec A`
* `S4.Def_RP_EtCompact_SgUnit`: S4-EtCompact, part 42: `Λ_U ≅ g_*Λ_η` at the generic point (K5)
* `S4.Def_RP_EtSheaves_UnramMain`: S4-EtSheaves, O10c part 5: the generic Galois representation of a lisse sheaf is unramified
* `S4.Def_RP_EtCompact_CechH`: S4-EtCompact: Cech complexes with extra codegeneracies; fibres of Cech nerves (O8c (B), file C1)
* `S4.Def_RP_EtCompact_God`: S4-EtCompact: the god sheaf of an etale sheaf (O8c (B), file C2b)
* `S4.Def_RP_EtCompact_CartanA`: S4-EtCompact: Cartan's lemma, sections part (O8c (B), file C5a)
* `S4.Def_RP_EtCompact_Germ`: S4-EtCompact: germs at the points `geomPtAt x` (O8c (B), file C6a)
* `S4.Def_RP_EtCompact_CoInd`: S4-EtCompact, A1: co-induction from an open subgroup (group layer for `R²g_* = 0`)
* `S4.Def_RP_EtCompact_RepExt`: S4-EtCompact, O9b part 2: extensions of `Λ` by a representation and 1-cocycles (pure algebra)
* `S4.Def_RP_EtCompact_Ext1`: S4-EtCompact, O9b part 1: `Ext¹` classes and extensions (any abelian category)
* `S4.Def_RP_EtSheaves_FVMap`: S4-EtSheaves, part O10e(ii): `V ↦ F_V` is a functor, compatible with the stalk isomorphisms
* `S4.Def_RP_EtCompact_KumDec`: S4-EtCompact, part 46: every finite-image Galois character is a sum of Kummer characters (F3 of plan v5)
* `S4.Def_RP_EtCompact_FixFld`: S4-EtCompact, part 47: elements fixed by the stabiliser of an embedding (F4a of plan v5)
* `S4.Def_RP_EtCompact_FibMk`: S4-EtCompact, B1b: fibre points from embeddings, and finite fixing sets
* `S4.Def_RP_EtCompact_GPtIso`: S4-EtCompact, B1d: isomorphic geometric points, and the generic point through `g`
* `S4.Def_RP_EtCompact_Shrink`: S4-EtCompact: shrinking a neighbourhood of a germ (O8c (B), file C6c1)
* `S4.Def_RP_EtCompact_GenUnit`: S4-EtCompact, D1: the unit `F ⟶ g_* g^* F` is an isomorphism at the generic point
* `S4.Def_RP_EtArtinVan_Desc1`: S4-EtArtinVan, part `Desc1`: a finite extension of `k(X)` descends to a finite field of constants
-/

set_option autoImplicit false

-- ===== S4.Def_RP_EtSheaves_Const =====
section

/-!
# S4-EtSheaves, part 3: constant, locally constant and lisse etale sheaves

`constSh Λ X M` is the constant sheaf with value `M` (Mathlib's `constantSheaf`: sheafification of the
constant presheaf), `unitSh Λ X = Λ_X`. Its stalk at every geometric point is `M` (`constStalkIso`), and
`f^*` of a constant sheaf is constant (`pullConstIso`: both are left adjoint to global sections).
`F` is locally constant (`IsLocConst`) if every point of `X` is in the image of an etale `U → X` with
`F|_U` constant; lisse (`IsLisse`, = locally constant constructible) if moreover the values are finite
`Λ`-modules. A lisse sheaf has finite stalks, and conversely a locally constant sheaf with finite stalks
is lisse (`isLisse_iff`).
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

namespace RamanujanPetersson.EtSheaves

universe u

variable (Λ : Type u) [CommRing Λ]

section PullConst

end PullConst

variable {X : Scheme.{u}}

variable {Λ}

theorem isLisse_unitSh : IsLisse Λ (unitSh Λ X) := isLisse_constSh _

/-- **Stalks of a lisse sheaf are finite**, at every geometric point. -/
theorem IsLisse.finite_stalkF {F : EtSh Λ X} (hF : IsLisse Λ F) (s : GeomPt X) :
    Module.Finite Λ ((s.stalkF Λ).obj F) := by
  obtain ⟨U, v, hv, M, hM, ⟨e⟩⟩ := hF s.center
  obtain ⟨e'⟩ := nonempty_stalk_iso U v M e s hv
  exact Module.Finite.equiv e'.toLinearEquiv.symm

end RamanujanPetersson.EtSheaves

end

end

-- ===== S4.Def_RP_EtSheaves_PullComp =====
section

/-!
# S4-EtSheaves, part 4: pullback along a composite; pullback preserves (locally) constant sheaves

`pullCompIso g f : (g ≫ f)^* ≅ f^* ⋙ g^*` (from base change along a composite and uniqueness of left
adjoints), `pullCongr` (equal maps give isomorphic pullbacks). Consequently `f^*` preserves locally
constant and lisse sheaves (`IsLocConst.pull`, `IsLisse.pull`): if `F|_U` is constant then
`(f^*F)|_(U ×_Y X)` is constant.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

namespace RamanujanPetersson.EtSheaves

universe u

variable (Λ : Type u) [CommRing Λ]

section Comp

end Comp

variable {X Y : Scheme.{u}} (f : X ⟶ Y) {Λ}

/-- If `F|_U ≅ M_U` for `U` etale over `Y`, then `(f^*F)|_(U ×_Y X) ≅ M`. -/
def pullLocalIso {F : EtSh Λ Y} (U : Y.Etale) (M : ModuleCat.{u} Λ)
    (e : (pull U.hom Λ).obj F ≅ constSh Λ U.left M) :
    (pull ((etPull f).obj U).hom Λ).obj ((pull f Λ).obj F) ≅ constSh Λ ((etPull f).obj U).left M :=
  ((pullCompIso Λ (pullback.snd U.hom f) f).app F).symm ≪≫
    (pullCongr Λ (pullback.condition (f := U.hom) (g := f)).symm).app F ≪≫
    (pullCompIso Λ (pullback.fst U.hom f) U.hom).app F ≪≫
    (pull (pullback.fst U.hom f) Λ).mapIso e ≪≫ pullConst Λ (pullback.fst U.hom f) M

/-- **`f^*` preserves locally constant sheaves.** -/
theorem IsLocConst.pull {F : EtSh Λ Y} (hF : IsLocConst Λ F) :
    IsLocConst Λ ((EtSheaves.pull f Λ).obj F) := by
  intro x
  obtain ⟨U, v, hv, M, ⟨e⟩⟩ := hF (f x)
  obtain ⟨z, -, hz⟩ := Scheme.Pullback.exists_preimage_pullback v x hv
  exact ⟨(etPull f).obj U, z, hz, M, ⟨pullLocalIso f U M e⟩⟩

end RamanujanPetersson.EtSheaves

end

end

-- ===== S4.Def_RP_EtSheaves_GalEt =====
section

/-!
# S4-EtSheaves, part O10d-1: Galois covers with trivial inertia are etale (Chase-Harrison-Rosenberg)

Let a finite group `G` act on `B` with `A = B^G` (`IsGaloisGroup G A B`), `A → B` injective and finite, and every
inertia group at a maximal ideal of `B` trivial. Then (Chase-Harrison-Rosenberg, Thm 1.3):

* `exists_chr`: there are `x y : Fin n → B` with `∑ x_i y_i = 1` and `∑ x_i σ(y_i) = 0` for `σ ≠ 1` (`CHR`);
* `projective`: `B` is a projective `A`-module (dual basis `b = ∑ tr(y_i b) x_i`, `sum_trL_smul`);
* `phi_injective`, `phi_surjective`, `torsorEquiv`: `B ⊗_A B ≅ Π_G B`, `b ⊗ b' ↦ (b σ(b'))_σ`;
* `formallyUnramified`, HEADLINE `etale`: `A → B` is etale.

For a `GalCover` `C` this gives `GalCover.etale C : Algebra.Etale A C.B`, the scheme form `GalCover.etale_spec`, and
the torsor isomorphism `GalCover.torsorEquiv C : C.B ⊗[A] C.B ≃ₐ[A] (C.G → C.B)`.
-/

set_option autoImplicit false

open TensorProduct

noncomputable section

namespace RamanujanPetersson.EtSheaves

namespace GalEt

section Pair

end Pair

section Trace

end Trace

section Torsor

variable (A : Type*) {B : Type*} (G : Type*) [CommRing A] [CommRing B] [Algebra A B] [Group G]
  [MulSemiringAction G B] [SMulCommClass G A B]

variable {A G} [Fintype G] {n : ℕ} {x y : Fin n → B}

variable [IsGaloisGroup G A B] [FaithfulSMul A B]

theorem phi_injective (h : CHR G x y) : Function.Injective (phi A G (B := B)) := fun u v huv =>
  (psi_phi h u).symm.trans ((congrArg (psi x y) huv).trans (psi_phi h v))

/-- The torsor isomorphism `B ⊗_A B ≅ Π_G B`. -/
def torsorEquiv (h : CHR G x y) : B ⊗[A] B ≃ₐ[A] (G → B) :=
  AlgEquiv.ofBijective (phi A G) ⟨phi_injective h, phi_surjective h⟩

end Torsor

section Etale

end Etale

end GalEt

end RamanujanPetersson.EtSheaves

namespace RamanujanPetersson.GalCover

attribute [local instance] GalCover.ring GalCover.dom GalCover.alg GalCover.inj GalCover.fin GalCover.grp GalCover.fG GalCover.act GalCover.gal

end RamanujanPetersson.GalCover

end

end

-- ===== S4.Def_RP_EtSheaves_FV =====
section

/-!
# S4-EtSheaves, part O10d-2(ii): the sheaf `F_V` of a representation of a Galois group

* `eqSh S a b`: for an etale sheaf `S` and families `a b : ι → (S ⟶ S)`, the subsheaf of sections `s` with
  `a i s = b i s` for all `i` (glued in `S`, membership by separatedness: `existsUnique_glueS`, `sep_eq`).
* For a Galois cover `C : GalCover A` (`π : Y = Spec B → X = Spec A`) and a representation `ρ` of `G` on `V`:
  `G` acts on `U ×_X Y` over `X` by `1 × σ_Y` (`tE`, natural in `U`), hence on `SV : U ↦ V_X(U ×_X Y)` (`aS`), and on
  values by `ρ(σ⁻¹)` (`th`, `bS`). `FV C Λ V ρ := eqSh (SV C Λ V) (aS C Λ V) (bS C Λ V ρ)`.
* `sec_tE`: `ι τ ≫ (1 × σ_Y) = ι (τ σ)`; `mem_FV_iff`: for `T` etale over `Y`, a section `s` of `V_X` over `T ×_X Y`
  lies in `F_V(T)` iff `s(τσ) = ρ(σ⁻¹) s(τ)` for all `σ τ`, where `s(τ)` is the restriction of `s` along `ι τ`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

namespace RamanujanPetersson.EtSheaves

section EqSh

universe u

variable {Λ : Type u} [CommRing Λ] {Z : Scheme.{u}}

variable (S : EtSh Λ Z) {ι : Type*} (a b : ι → (S ⟶ S))

theorem isSheaf_eqPre : Presheaf.IsSheaf (Scheme.smallEtaleTopology Z) (eqPre S a b) := by
  refine Presheaf.isSheaf_of_isSheaf_comp _ _ (forget (ModuleCat.{u} Λ) ⋙ uliftFunctor.{u + 1, u})
    ((isSheaf_iff_isSheaf_of_type (J := Scheme.smallEtaleTopology Z)
      (P := eqPre S a b ⋙ forget (ModuleCat.{u} Λ) ⋙ uliftFunctor.{u + 1, u})).2 ?_)
  intro U R hR x hx
  obtain ⟨s, hs, hu⟩ := existsUnique_glueS S R hR (fun V f h => (x f h).down.1) (by
    intro V₁ V₂ W f₁ f₂ h₁ h₂ g₁ g₂ e
    exact congrArg (fun t => t.down.1) (hx g₁ g₂ h₁ h₂ e))
  have hmem : s ∈ eqSecSub S a b U := (mem_eqSecSub S a b s).2 fun i =>
    sep_eq S R hR _ _ fun V f h => by
      rw [← app_map (a i) f, ← app_map (b i) f, hs f h]
      exact (mem_eqSecSub S a b _).1 (x f h).down.2 i
  refine ⟨ULift.up ⟨s, hmem⟩, fun V f h => ?_, fun t ht => ?_⟩
  · apply ULift.ext
    apply Subtype.ext
    exact hs f h
  · apply ULift.ext
    apply Subtype.ext
    exact hu t.down.1 fun V f h => congrArg (fun t => t.down.1) (ht f h)

/-- **The equaliser subsheaf** `U ↦ {s ∈ S(U) | ∀ i, a i s = b i s}`. -/
def eqSh : EtSh Λ Z := ⟨eqPre S a b, isSheaf_eqPre S a b⟩

/-- Its inclusion into `S`. -/
def eqι : eqSh S a b ⟶ S :=
  ObjectProperty.homMk
    { app := fun U => ModuleCat.ofHom (eqSecSub S a b U.unop).subtype
      naturality := fun _ _ _ => ModuleCat.hom_ext (LinearMap.ext fun _ => rfl) }

end EqSh

namespace TorSec

attribute [local instance] GalCover.ring GalCover.dom GalCover.alg GalCover.inj GalCover.fin GalCover.grp GalCover.fG GalCover.act GalCover.gal

end TorSec

end RamanujanPetersson.EtSheaves

end

end

-- ===== S4.Def_RP_EtSheaves_Faith =====
section

/-!
# S4-EtSheaves, part 33 (O10a): the stalk functor is faithful on lisse sheaves over a connected base

Germs of constant sections span the stalks of a constant sheaf (`constUnit_germ`); a section of a constant sheaf
has locally constant germs (`germ_constSh`, from local surjectivity of sheafification), so for maps `φ ψ` of constant
sheaves with finite source the locus of geometric points where their stalks agree is locally constant
(`constMap_stalk_locConst`). Transporting along a common etale trivialisation (`exists_common_triv`) gives the same
for `φ ψ : F ⟶ G` with `F` lisse and `G` locally constant (`stalkEq_locConst`). Headline: on a connected `X`, the stalk
functor at ANY geometric point is faithful on such maps (`stalk_faithful`, `stalkF_map_injective`).
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

namespace RamanujanPetersson.EtSheaves

universe u

variable {Λ : Type u} [CommRing Λ]

namespace GeomPt

end GeomPt

/-- **Maps of constant sheaves with finite source have locally constant stalks**: the predicate "the stalks of `φ`
and `ψ` agree at `t'`" is constant for `t'` centred near the centre of `t`. -/
theorem constMap_stalk_locConst {Y : Scheme.{u}} {M N : ModuleCat.{u} Λ} [Module.Finite Λ M]
    (φ ψ : constSh Λ Y M ⟶ constSh Λ Y N) (t : GeomPt Y) :
    ∃ O : Set Y, IsOpen O ∧ t.center ∈ O ∧ ∀ t' : GeomPt Y, t'.center ∈ O →
      ((t'.stalkF Λ).map φ = (t'.stalkF Λ).map ψ ↔ (t.stalkF Λ).map φ = (t.stalkF Λ).map ψ) := by
  obtain ⟨S, hS⟩ := Module.Finite.fg_top (R := Λ) (M := M)
  obtain ⟨c, hc⟩ : ∃ c : M → (constSh Λ Y N).obj.obj (op (etId Y)), ∀ m, c m =
      (φ.hom.app (op (etId Y))).hom ((constUnit M (etId Y)).hom m) -
        (ψ.hom.app (op (etId Y))).hom ((constUnit M (etId Y)).hom m) := ⟨_, fun _ => rfl⟩
  choose O hO hcO n hn using fun m => germ_constSh N (c m) t
  have char : ∀ t' : GeomPt Y, (t'.stalkF Λ).map φ = (t'.stalkF Λ).map ψ ↔
      ∀ m ∈ S, (t'.point.toPresheafFiber (etId Y) t'.top (constSh Λ Y N).obj).hom (c m) = 0 := by
    intro t'
    constructor
    · intro e m _
      have h1 := constMap_germ φ t' m
      have h2 := constMap_germ ψ t' m
      rw [e] at h1
      rw [hc, map_sub, ← h1, ← h2, sub_self]
    · intro h
      rw [← cancel_epi (constStalkIso Λ t' M).inv]
      apply ModuleCat.hom_ext
      refine LinearMap.ext_on hS ?_
      intro m hm
      have := h m (Finset.mem_coe.1 hm)
      rw [hc, map_sub, sub_eq_zero] at this
      rw [ModuleCat.hom_comp, ModuleCat.hom_comp, LinearMap.comp_apply, LinearMap.comp_apply,
        constMap_germ, constMap_germ, this]
  refine ⟨⋂ m ∈ S, O m, isOpen_biInter_finset fun m _ => hO m, Set.mem_iInter₂.2 fun m _ => hcO m,
    fun t' ht' => ?_⟩
  rw [char t', char t]
  refine forall₂_congr fun m hm => ?_
  rw [hn m t' (Set.mem_iInter₂.1 ht' m hm), hn m t (hcO m)]
  exact (iso_inv_eq_zero (constStalkIso Λ t' N) (n m)).trans (iso_inv_eq_zero (constStalkIso Λ t N) (n m)).symm

variable {X : Scheme.{u}}

/-- A lisse `F` and a locally constant `G` are constant on one etale neighbourhood of any point. -/
theorem exists_common_triv {F G : EtSh Λ X} (hF : IsLisse Λ F) (hG : IsLocConst Λ G) (x : X) :
    ∃ (Y : Scheme.{u}) (h : Y ⟶ X) (_ : Etale h) (y : Y), h y = x ∧
      ∃ (M N : ModuleCat.{u} Λ), Module.Finite Λ M ∧
        Nonempty ((pull h Λ).obj F ≅ constSh Λ Y M) ∧ Nonempty ((pull h Λ).obj G ≅ constSh Λ Y N) := by
  obtain ⟨U, v, hv, M, hM, ⟨eF⟩⟩ := hF x
  obtain ⟨W, w, hw, N, ⟨eG⟩⟩ := hG.pull U.hom v
  refine ⟨W.left, W.hom ≫ U.hom, inferInstance, w, by rw [Scheme.Hom.comp_apply, hw, hv], M, N, hM,
    ⟨(pullCompIso Λ W.hom U.hom).app F ≪≫ (pull W.hom Λ).mapIso eF ≪≫ pullConst Λ W.hom M⟩,
    ⟨(pullCompIso Λ W.hom U.hom).app G ≪≫ eG⟩⟩

end RamanujanPetersson.EtSheaves

end

end

-- ===== S4.Def_RP_EtSheaves_GalAct =====
section

/-!
# S4-EtSheaves, part 23: the Galois action on stalks

An automorphism `τ` of `Spec Ω` over `X` is an endomorphism of the point `s` of the small etale site (lifts
`a ↦ τ ≫ a`), so it acts on the stalk functor (`stalkAut`, contravariantly in `τ`). At the geometric point
`geomPtAt x` (`Ω` a separable closure of `κ(x)`) every `σ ∈ Gal(Ω/κ(x))` gives `Spec σ` over `X`, and
`σ ↦ (Spec σ)^*` is a representation `galRep F x` of `Gal(Ω/κ(x))` on `F_x̄`, natural in `F`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

namespace RamanujanPetersson.EtSheaves

universe u

namespace GeomPt

end GeomPt

variable {X : Scheme.{u}}

theorem galSpec_comp (x : X) (σ : Gal x) : galSpec x σ ≫ (geomPtAt x).pt = (geomPtAt x).pt := by
  change Spec.map (CommRingCat.ofHom (σ : SeparableClosure (X.residueField x) →+* SeparableClosure (X.residueField x))) ≫
      Spec.map (CommRingCat.ofHom (algebraMap (X.residueField x) (SeparableClosure (X.residueField x)))) ≫
        X.fromSpecResidueField x =
    Spec.map (CommRingCat.ofHom (algebraMap (X.residueField x) (SeparableClosure (X.residueField x)))) ≫
      X.fromSpecResidueField x
  have e : (σ : SeparableClosure (X.residueField x) →+* SeparableClosure (X.residueField x)).comp
      (algebraMap (X.residueField x) (SeparableClosure (X.residueField x))) =
      algebraMap (X.residueField x) (SeparableClosure (X.residueField x)) := by
    ext a
    simp
  rw [← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp, e]

theorem galSpec_one (x : X) : galSpec x 1 = 𝟙 _ := by
  rw [galSpec, ← Spec.map_id]
  congr 1

theorem galSpec_mul (x : X) (σ ρ : Gal x) : galSpec x (σ * ρ) = galSpec x σ ≫ galSpec x ρ := by
  rw [galSpec, galSpec, galSpec, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  rfl

end RamanujanPetersson.EtSheaves

end

end

-- ===== S4.Def_RP_EtSheaves_GenBr =====
section

/-!
# S4-EtSheaves, part O10b: the generic Galois group maps onto `π₁(Spec A)`

For a field `K` (a fraction field of `A`), a field `κ` with `K → κ`, and a separably closed `Ω/κ`, the maximal
unramified extension `K_U = maxUnram A K` embeds into `Ω` over `K` (`emb`), and restriction along this embedding is a
continuous group homomorphism `toPi1 : Gal(Ω/κ) →* Pi1 A K` (`emb_toPi1`), surjective when `K → κ` is onto
(`toPi1_surjective`), with kernel the automorphisms fixing `emb(K_U)` (`toPi1_eq_one_iff`).

Specialised to the generic point `η = ⊥` of `Spec A` (`κ(η) ≅ K`, `fracIso`), this is the bridge
`genToPi1 : Gal η →* Pi1 A K` from the Galois group acting on stalks at `η̄` (`galRep`) to `GalCover`'s `π₁`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory

noncomputable section

namespace RamanujanPetersson.EtSheaves

namespace GenBr

section Abstract

variable (A K : Type) [CommRing A] [Field K] [Algebra A K]
variable (Ω : Type) [Field Ω] [Algebra K Ω] [IsSepClosed Ω]

attribute [local instance] embAlg

attribute [local instance] embTower

variable (κ : Type) [Field κ] [Algebra K κ] [Algebra κ Ω] [IsScalarTower K κ Ω]

/-- If `K → κ` is onto and `Ω/κ` is Galois, every element of `π₁` comes from `Gal(Ω/κ)`. -/
theorem toPi1_surjective [IsGalois κ Ω] (h : Function.Surjective (algebraMap K κ)) :
    Function.Surjective (toPi1 A K Ω κ) := by
  have hb : Function.Bijective (algebraMap K κ) := ⟨(algebraMap K κ).injective, h⟩
  haveI : IsGalois K Ω := IsGalois.of_equiv_equiv (F := κ) (E := Ω)
    (f := (RingEquiv.ofBijective (algebraMap K κ) hb).symm) (g := RingEquiv.refl Ω) (by
      ext c
      show algebraMap K Ω ((RingEquiv.ofBijective (algebraMap K κ) hb).symm c) = algebraMap κ Ω c
      rw [IsScalarTower.algebraMap_apply K κ Ω]
      congr 1
      exact (RingEquiv.ofBijective (algebraMap K κ) hb).apply_symm_apply c)
  intro τ
  have hσ : ∀ c : κ, (τ.liftNormal Ω) (algebraMap κ Ω c) = algebraMap κ Ω c := by
    intro c
    obtain ⟨k, rfl⟩ := h c
    rw [← IsScalarTower.algebraMap_apply K κ Ω]
    exact (τ.liftNormal Ω).commutes k
  refine ⟨AlgEquiv.ofRingEquiv (f := (τ.liftNormal Ω).toRingEquiv) hσ, ?_⟩
  refine AlgEquiv.ext fun x => ?_
  apply (emb A K Ω).toRingHom.injective
  show emb A K Ω (toPi1 A K Ω κ _ x) = emb A K Ω (τ x)
  rw [emb_toPi1]
  exact τ.liftNormal_commutes Ω x

/-- `toPi1` is continuous for the Krull topologies. -/
theorem toPi1_continuous [Algebra.IsSeparable κ Ω] : Continuous (toPi1 A K Ω κ) := by
  apply continuous_of_continuousAt_one _ (continuousAt_def.mpr _)
  intro N hN
  rw [map_one, krullTopology_mem_nhds_one_iff] at hN
  obtain ⟨L, hL, hO⟩ := hN
  let S : Set Ω := Set.range (fun i => emb A K Ω ((Module.finBasis K L i : L) : maxUnram A K))
  haveI : Finite S := Finite.Set.finite_range _
  haveI : FiniteDimensional κ (IntermediateField.adjoin κ S) :=
    IntermediateField.finiteDimensional_adjoin (fun x _ => Algebra.IsSeparable.isIntegral κ x)
  apply mem_nhds_iff.mpr
  refine ⟨((IntermediateField.adjoin κ S).fixingSubgroup : Set (Ω ≃ₐ[κ] Ω)), ?_,
    IntermediateField.fixingSubgroup_isOpen _, (IntermediateField.adjoin κ S).fixingSubgroup.one_mem⟩
  intro σ hσ
  apply hO
  simp only [SetLike.mem_coe] at hσ ⊢
  rw [IntermediateField.mem_fixingSubgroup_iff] at hσ
  apply mem_fixingSubgroup_of_basis
  intro i
  apply (emb A K Ω).toRingHom.injective
  show emb A K Ω (toPi1 A K Ω κ σ _) = emb A K Ω _
  rw [emb_toPi1]
  exact hσ _ (IntermediateField.subset_adjoin κ S ⟨i, rfl⟩)

end Abstract

section Generic

variable (A K : Type) [CommRing A] [IsDomain A] [Field K] [Algebra A K] [IsFractionRing A K]

attribute [local instance] genAlg

attribute [local instance] genAlgSep

theorem genTower : IsScalarTower K (genField A) (SeparableClosure (genField A)) :=
  IsScalarTower.of_algebraMap_eq (fun _ => rfl)

attribute [local instance] genTower

/-- The bridge `Gal(κ(η)^sep/κ(η)) →* π₁(Spec A) = Gal(K_U/K)` at the generic point. -/
def genToPi1 : Gal (genPt A) →* Pi1 A K := toPi1 A K (SeparableClosure (genField A)) (genField A)

/-- The embedding `K_U → κ(η)^sep` underlying `genToPi1`. -/
def genEmb : maxUnram A K →+* SeparableClosure (genField A) :=
  (emb A K (SeparableClosure (genField A))).toRingHom

end Generic

end GenBr

end RamanujanPetersson.EtSheaves

end

end

-- ===== S4.Def_RP_PicDescent_E4 =====
section

/-!
# S4-PicDescent, part E4 (review R6): function fields whose full constant field is `F_(q^d)`

For a function field `F / Fq` with full constant field `K = constField Fq F` (`#K = q ^ d`, `d = [K : Fq]`,
`card_constField`), `F` is rebased as a function field over `K` with the same separating element `x`:
* instances `Algebra K[X] F` (`x ↦ xF Fq F`), `Algebra (RatFunc K) F`, the towers, `FunctionField K F`,
  `Algebra.IsSeparable (RatFunc K) F`; `xF_constField : xF K F = xF Fq F`;
* `constField_K : constField K F = ⊥` (`F / K` is geometrically connected),
  `exists_deg_one_K` (F. K. Schmidt over `K`), `finite_Pic0_K`;
so parts A–E apply over `K` with `q ^ d` in place of `q`; the `K`-Frobenius is `π ^ d` (`mem_Lc_K`).
Restated over `K`: `picBarEquivK`, `pic0BarEquivK`, `picBaseEquivK`, `pic0BaseEquivK`, `classNumber_barK`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open scoped Polynomial
open IsDedekindDomain Polynomial

namespace RamanujanPetersson.PicDescent

open Places ZetaSB

section Rebase

variable (Fq : Type*) [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)]
variable (F : Type*) [Field F] [Algebra Fq F] [Algebra Fq[X] F] [Algebra (RatFunc Fq) F]
  [IsScalarTower Fq[X] (RatFunc Fq) F] [IsScalarTower Fq Fq[X] F] [FunctionField Fq F]
  [Algebra.IsSeparable (RatFunc Fq) F]

instance functionField_K : FunctionField (constField Fq F) F := by
  let _ : Algebra (RatFunc Fq) (RatFunc (constField Fq F)) := (ratMap Fq (constField Fq F)).toAlgebra
  have : IsScalarTower (RatFunc Fq) (RatFunc (constField Fq F)) F :=
    IsScalarTower.of_algebraMap_eq fun g =>
      (RingHom.congr_fun (compat_rat_hom (F := F) (F' := F) (hx_K Fq F)) g).symm
  exact Module.Finite.of_restrictScalars_finite (RatFunc Fq) (RatFunc (constField Fq F)) F

instance isSeparable_ratK : Algebra.IsSeparable (RatFunc (constField Fq F)) F := by
  let _ : Algebra (RatFunc Fq) (RatFunc (constField Fq F)) := (ratMap Fq (constField Fq F)).toAlgebra
  have : IsScalarTower (RatFunc Fq) (RatFunc (constField Fq F)) F :=
    IsScalarTower.of_algebraMap_eq fun g =>
      (RingHom.congr_fun (compat_rat_hom (F := F) (F' := F) (hx_K Fq F)) g).symm
  exact Algebra.isSeparable_tower_top_of_isSeparable (RatFunc Fq) (RatFunc (constField Fq F)) F

section Descent

-- `Algebra K Ω` and `IsScalarTower K F Ω` are Mathlib's intermediate-field instances (through `F`).

end Descent

end Rebase

end RamanujanPetersson.PicDescent


end

-- ===== S4.Def_RP_EtCompact_ExtAdj =====
section

/-!
# S4-EtCompact, part 1: `Ext` along an adjunction

For an adjunction `L ⊣ R` between abelian categories with `R` exact and `L` preserving
monomorphisms (so `R` preserves injective objects), the map
`e ↦ mk₀ (η_A) ∘ R(e) : Ext (L A) B n → Ext A (R B) n` is bijective.
Proof: induction on `n` with injective presentations of `B`, as in
`Functor.mapExt_bijective_of_preservesInjectiveObjects`.
-/

set_option autoImplicit false

open CategoryTheory Limits Abelian

noncomputable section

namespace RamanujanPetersson.EtCompact

universe w v v' u u'

variable {C : Type u} [Category.{v} C] [Abelian C]
variable {D : Type u'} [Category.{v'} D] [Abelian D]
variable [HasExt.{w} C] [HasExt.{w} D]
variable {L : C ⥤ D} {R : D ⥤ C} (adj : L ⊣ R)
variable [R.Additive] [PreservesFiniteLimits R] [PreservesFiniteColimits R]

/-- The adjunction isomorphism `Ext (L A) B n ≃+ Ext A (R B) n`. -/
def extAdjEquiv [EnoughInjectives D] [L.PreservesMonomorphisms] (A : C) (B : D) (n : ℕ) :
    Ext (L.obj A) B n ≃+ Ext A (R.obj B) n :=
  AddEquiv.ofBijective (extAdjMap adj A B n) (extAdjMap_bijective adj A B n)

theorem extAdjEquiv_apply [EnoughInjectives D] [L.PreservesMonomorphisms] (A : C) (B : D) (n : ℕ)
    (e : Ext (L.obj A) B n) : extAdjEquiv adj A B n e = extAdjMap adj A B n e :=
  rfl

end RamanujanPetersson.EtCompact

end

end

-- ===== S4.Def_RP_EtCompact_Exact =====
section

/-!
# S4-EtCompact, part 2: exactness of `f^*`, `i_*` (closed) and `j_!` (open)

Exactness is detected on stalks (`exact_iff_stalk`, `exact_of_family`):
* `f^*` for every `f`: `(f^*F)_s ≅ F_(s ≫ f)` (`pullStalkIso`);
* `i_*` for a closed immersion `i`: at points of `Z`, `i_* ⋙ (t ≫ i)-stalk ≅ t-stalk` (counit iso),
  off `Z` the stalks vanish;
* `j_!` for an open immersion `j`: `lshStalkIso` on the image, zero stalks off it.
Each functor is additive and preserves homology, hence preserves finite limits and colimits.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits

noncomputable section

namespace RamanujanPetersson.EtCompact

open RamanujanPetersson.EtSheaves

universe u

variable (Λ : Type u) [CommRing Λ]

section Pull

variable {X Y : Scheme.{u}} (f : X ⟶ Y)

/-- `f^*` is exact. -/
theorem pull_map_exact (S : ShortComplex (EtSh Λ Y)) (hS : S.Exact) :
    (S.map (pull f Λ)).Exact := by
  rw [exact_iff_stalk]
  intro x
  exact exact_stalk_of_natIso Λ (geomPtAt x) ((geomPtAt x).map f) (pullStalkIso f Λ (geomPtAt x)) S hS

instance pull_preservesHomology : (pull f Λ).PreservesHomology :=
  Functor.preservesHomology_of_map_exact _ (pull_map_exact Λ f)

end Pull

section Closed

end Closed

section Open

end Open

end RamanujanPetersson.EtCompact

end

end

-- ===== S4.Def_RP_EtCompact_GenFrac =====
section

/-!
# S4-EtCompact, part 49: the generic point as an `A`-algebra (F4c of plan v5)

`A` a domain, `η` the generic point of `U = Spec A`, `Y = Spec κ(η)` with its point `x0 = ptOf η`,
`g : Y ⟶ U` (`= SgUnit.gη A`), `κ0 = κ(x0)`, `Ω = κ0^sep`.

* `botIso A : (⊥ : Ideal A).ResidueField ≃+* κ0`; instances `Algebra A κ0`, **`IsFractionRing A κ0`**,
  `Algebra A Ω`, `IsScalarTower A κ0 Ω`;
* `map_ptResidueIso_hom`, **`map_algebraMap`**: `Spec (A → κ0) = (Y → κ(x0)) ≫ g`;
* **`preimage_pt`**: the ring map of `x̄ ≫ g : Spec Ω → U` is `algebraMap A Ω`;
* **`phiA A V e he a : B →ₐ[A] Ω`**: `FibPt.phi` at a fibre point of `g^* V` as an `A`-algebra map.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

namespace RamanujanPetersson.EtCompact.GenFrac

open RamanujanPetersson.EtSheaves

variable (A : Type) [CommRing A] [IsDomain A]

/-- `FibPt.phi` at a fibre point of `g^* V` as an `A`-algebra map `B →ₐ[A] Ω`. -/
def phiA {B : Type} [CommRing B] [Algebra A B] (V : (Spec (CommRingCat.of A)).Etale)
    (e : V.left ⟶ Spec (CommRingCat.of B)) (he : e ≫ Spec.map (CommRingCat.ofHom (algebraMap A B)) = V.hom)
    (a : (geomPtAt (x0 A)).point.fiber.obj ((etPull (gen A)).obj V)) : B →ₐ[A] SeparableClosure (κ0 A) :=
  { toRingHom := (FibPt.phi (x0 A) (gen A) V e a).hom
    commutes' := fun r => congrArg (fun f => f.hom r)
      ((FibPt.phi_comp (x0 A) (CommRingCat.ofHom (algebraMap A B)) he a).trans (preimage_pt A)) }

end RamanujanPetersson.EtCompact.GenFrac

end

end

-- ===== S4.Def_RP_EtSheaves_Trans =====
section

/-!
# S4-EtSheaves, O10f part a: lifts of `geomPtAt x` with the same centre differ by a Galois element

For an etale `W → X` and two lifts `a, b : Spec Ω → W` of the geometric point `geomPtAt x` (`Ω = κ(x)^sep`) that hit
the same point `w` of `W`, there is `σ ∈ Gal(Ω/κ(x))` with `σ · a = b` (`exists_galAct_eq`): both lifts are
`κ(x)`-embeddings `κ(w) → Ω`, which differ by an automorphism of the normal extension `Ω`. Consequently the germs of a
section at `a` and `b` differ by `σ` (`exists_germ_galRep`), with `σ` independent of the sheaf.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

namespace RamanujanPetersson.EtSheaves

universe u

namespace Trans

variable {X : Scheme.{u}} (x : X)

/-- The pair form of the transitivity statement. -/
theorem exists_pair {W : Scheme.{u}} (g : W ⟶ X) (w : W)
    (α β : W.residueField w ⟶ CommRingCat.of (SeparableClosure (X.residueField x)))
    (hα : (Spec.map α ≫ W.fromSpecResidueField w) ≫ g = (geomPtAt x).pt)
    (hβ : (Spec.map β ≫ W.fromSpecResidueField w) ≫ g = (geomPtAt x).pt) :
    ∃ σ : Gal x, galSpec x σ ≫ (Spec.map α ≫ W.fromSpecResidueField w) =
      Spec.map β ≫ W.fromSpecResidueField w := by
  obtain ⟨e, he⟩ := lift_cond x g w α hα
  obtain ⟨e', he'⟩ := lift_cond x g w β hβ
  let φ : X.residueField x ⟶ W.residueField w := (X.residueFieldCongr e).inv ≫ g.residueFieldMap w
  have h₁ : α.hom.comp φ.hom = algebraMap (X.residueField x) (SeparableClosure (X.residueField x)) := by
    have : φ ≫ α = CommRingCat.ofHom (algebraMap (X.residueField x) _) := by
      show (X.residueFieldCongr e).inv ≫ g.residueFieldMap w ≫ α = _
      rw [he]
      exact Iso.inv_hom_id_assoc (X.residueFieldCongr e) _
    exact congrArg CommRingCat.Hom.hom this
  have h₂ : β.hom.comp φ.hom = algebraMap (X.residueField x) (SeparableClosure (X.residueField x)) := by
    have : φ ≫ β = CommRingCat.ofHom (algebraMap (X.residueField x) _) := by
      show (X.residueFieldCongr e).inv ≫ g.residueFieldMap w ≫ β = _
      rw [he']
      exact Iso.inv_hom_id_assoc (X.residueFieldCongr e) _
    exact congrArg CommRingCat.Hom.hom this
  obtain ⟨σ, hσ⟩ := exists_algEquiv_comp (K := X.residueField x) (L := W.residueField w)
    (Ω := SeparableClosure (X.residueField x)) φ.hom α.hom β.hom h₁ h₂
  refine ⟨σ, ?_⟩
  rw [galSpec, ← Category.assoc, ← Spec.map_comp]
  congr 2
  exact CommRingCat.hom_ext (RingHom.ext fun t => hσ t)

end Trans

end RamanujanPetersson.EtSheaves

end

end

-- ===== S4.Def_RP_EtSheaves_ChartSch =====
section

/-!
# S4-EtSheaves, O10f part e2: charts for lisse sheaves on `Spec A`

Let `A` be a noetherian integrally closed domain and `G` a lisse etale sheaf on `Spec A`. Then `G` has charts at the
generic point (`hChart`): every point `u` of every etale `U → Spec A` has an etale neighbourhood `T → Spec A` over `U`
on which `G` is constant and which has at most one point over the generic point.

Proof: take a trivialising `U₁ → Spec A` for `G` at the image of `u`, a point `p` of `U ×_{Spec A} U₁` over `u`, an
affine open `Spec R ⊆ U ×_{Spec A} U₁` around `p` (`R` is etale over `A`), and the localisation
`Spec (R_{f₀})_{f₁} ⊆ Spec R` of `ChartAlg.exists_chartAlg` (`chart_of` assembles the chart).
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

namespace RamanujanPetersson.EtSheaves

universe u

namespace ChartSch

section Abstract

variable {Λ : Type u} [CommRing Λ] {X : Scheme.{u}} (x0 : X) {G : EtSh Λ X}

/-- **Assembling a chart**: an etale `ι : T ⟶ U ×_X U₁` with `G|_{U₁}` constant, a point of `T` over `u` and at most
one point of `T` over `x0` give a chart of `G` at `u`. -/
theorem chart_of {U U₁ : X.Etale} (u : U.left) {T : Scheme.{u}} (ι : T ⟶ pullback U.hom U₁.hom) [Etale ι]
    (M : ModuleCat.{u} Λ) (e : (pull U₁.hom Λ).obj G ≅ constSh Λ U₁.left M) (w : T)
    (hw : pullback.fst U.hom U₁.hom (ι w) = u)
    (huniq : ∀ w₁ w₂ : T, U₁.hom (pullback.snd U.hom U₁.hom (ι w₁)) = x0 →
      U₁.hom (pullback.snd U.hom U₁.hom (ι w₂)) = x0 → w₁ = w₂) :
    ∃ (T : Scheme.{u}) (h : T ⟶ X) (_ : Etale h)
      (g : (etComp h).obj (etId T) ⟶ U) (w : ((etComp h).obj (etId T)).left), g.left w = u ∧
      (∃ M : ModuleCat.{u} Λ, Nonempty ((pull h Λ).obj G ≅ constSh Λ T M)) ∧
      ∀ w₁ w₂ : T, h w₁ = x0 → h w₂ = x0 → w₁ = w₂ := by
  have : Etale U.hom := U.prop
  have : Etale U₁.hom := U₁.prop
  refine ⟨T, (ι ≫ pullback.snd U.hom U₁.hom) ≫ U₁.hom, inferInstance,
    MorphismProperty.Over.homMk (ι ≫ pullback.fst U.hom U₁.hom) ?_ trivial, w, ?_,
    ⟨M, ⟨(pullCompIso Λ (ι ≫ pullback.snd U.hom U₁.hom) U₁.hom).app G ≪≫
      (pull (ι ≫ pullback.snd U.hom U₁.hom) Λ).mapIso e ≪≫
      pullConst Λ (ι ≫ pullback.snd U.hom U₁.hom) M⟩⟩, ?_⟩
  · show (ι ≫ pullback.fst U.hom U₁.hom) ≫ U.hom = 𝟙 T ≫ ((ι ≫ pullback.snd U.hom U₁.hom) ≫ U₁.hom)
    simp only [Category.id_comp, Category.assoc, pullback.condition]
  · show (ι ≫ pullback.fst U.hom U₁.hom) w = u
    rw [Scheme.Hom.comp_apply]
    exact hw
  · intro w₁ w₂ h₁ h₂
    rw [Scheme.Hom.comp_apply, Scheme.Hom.comp_apply] at h₁ h₂
    exact huniq w₁ w₂ h₁ h₂

end Abstract

section Spec

end Spec

end ChartSch

end RamanujanPetersson.EtSheaves

end

end

-- ===== S4.Def_RP_EtCompact_SgUnit =====
section

/-!
# S4-EtCompact, part 42: `Λ_U ≅ g_*Λ_η` at the generic point (K5)

For `g : Y ⟶ X` and a `Λ`-module `M`, `uC g M : M_X ⟶ g_* M_Y` is the sheafified map sending a constant section `m`
over `V` to the constant section `m` over `V ×_X Y` (`uC_constUnit`).
* `mono_uC`: it is a monomorphism when every nonempty etale `V` has nonempty `V ×_X Y` (constant sections over a
  nonempty object are injective, `constUnit_injective`, and every section is locally constant);
* `epi_uC`: it is an epimorphism when every point of every etale `V` has an etale neighbourhood `V'` with
  `V' ×_X Y` having at most one point (every section of `M_Y` over such an object is constant, `eq_constUnit`);
* **`isIso_uC_genPt`**, **`unitIsoPush`**: for `A` a noetherian integrally closed domain, `U = Spec A`, `η` its
  generic point and `g = Spec κ(η) ⟶ U`: `Λ_U ≅ g_* Λ_η` (charts with one generic point, `ChartSch.hChart`, and
  `g` a preimmersion, so `V ×_U Spec κ(η) ↪ V`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

namespace RamanujanPetersson.EtCompact

open RamanujanPetersson.EtSheaves

namespace SgUnit

universe u

section General

variable {Λ : Type u} [CommRing Λ] {X Y : Scheme.{u}} (g : Y ⟶ X) (M : ModuleCat.{u} Λ)

/-- **`uC` is a monomorphism** when nonempty etale objects have nonempty base change along `g`. -/
theorem mono_uC (hne : ∀ V : X.Etale, V.left → Nonempty ((etPull g).obj V).left) : Mono (uC g M) := by
  have hinj : ∀ V : X.Etale, Function.Injective ((uC g M).hom.app (op V)).hom := fun V => by
    refine (injective_iff_map_eq_zero _).2 fun d hd => ?_
    let R : Sieve V :=
      { arrows := fun _ f => ((constSh Λ X M).obj.map f.op).hom d = 0
        downward_closed := fun {_ _} {f} (hf : ((constSh Λ X M).obj.map f.op).hom d = 0) g => by
          show ((constSh Λ X M).obj.map (g ≫ f).op).hom d = 0
          rw [← map_map_apply, hf, map_zero] }
    have hR : R ∈ X.smallEtaleTopology V := (mem_smallEtale_iff V R).2 fun w => by
      obtain ⟨V1, f, v, ⟨n, hn⟩, hv⟩ := (mem_smallEtale_iff V _).1
        (Presheaf.imageSieve_mem X.smallEtaleTopology (toSheafify X.smallEtaleTopology (constPre M)) d) w
      have hn' : ((constSh Λ X M).obj.map f.op).hom d = (constUnit M V1).hom n := hn.symm
      obtain ⟨p⟩ := hne V1 v
      have h0 : (constUnit M ((etPull g).obj V1)).hom n = 0 := by
        rw [← uC_constUnit, ← hn', app_map, hd, map_zero]
        rfl
      have hn0 : n = 0 :=
        constUnit_injective M p (h0.trans (map_zero (constUnit M ((etPull g).obj V1)).hom).symm)
      refine ⟨V1, f, v, ?_, hv⟩
      show ((constSh Λ X M).obj.map f.op).hom d = 0
      rw [hn', hn0, map_zero]
    exact sep_eq (constSh Λ X M) R hR d 0 fun _ f (hf : ((constSh Λ X M).obj.map f.op).hom d = 0) =>
      hf.trans (map_zero _).symm
  have : ∀ V : X.Etaleᵒᵖ, Mono ((uC g M).hom.app V) := fun V =>
    (ModuleCat.mono_iff_injective _).2 (hinj V.unop)
  have : Mono (uC g M).hom := NatTrans.mono_of_mono_app _
  exact Sheaf.Hom.mono_of_presheaf_mono (f := uC g M)

end General

section Spec

end Spec

end SgUnit

end RamanujanPetersson.EtCompact

end

end

-- ===== S4.Def_RP_EtSheaves_UnramMain =====
section

/-!
# S4-EtSheaves, O10c part 5: the generic Galois representation of a lisse sheaf is unramified

For a lisse `F` on `Spec A` (`A` an integrally closed domain with fraction field `K`), the Galois
representation on the generic stalk `F_η̄` is trivial on the kernel of `Gal(κ(η)^sep/κ(η)) → π₁(Spec A)`
(`galRep_unram`). The fixed field `L0` of its (open) kernel is a finite Galois extension of `K`; its copy
in `K̄` is unramified over `A` (`unram`): an inertia element lifts (`InertiaLift.exists_inertia_lift`) to an
automorphism fixing a chart point (`Plumb.exists_chart`), hence `L0`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory

noncomputable section

namespace RamanujanPetersson.EtSheaves.UnramMain

open GenBr

attribute [local instance] genAlg genAlgSep genTower Plumb.genAlgA

variable (A K : Type) [CommRing A] [IsDomain A] [Field K] [Algebra A K] [IsFractionRing A K]

theorem tower : IsScalarTower A K (SeparableClosure (genField A)) :=
  IsScalarTower.of_algebraMap_eq (fun a => by
    show algebraMap (genField A) (SeparableClosure (genField A)) (Plumb.toGen A a) =
      algebraMap (genField A) (SeparableClosure (genField A)) (fracIso A K (algebraMap A K a))
    rw [fracIso_algebraMap'])

theorem isGaloisK : IsGalois K (SeparableClosure (genField A)) :=
  IsGalois.of_equiv_equiv (F := genField A) (E := SeparableClosure (genField A)) (f := (fracIso A K).symm)
    (g := RingEquiv.refl _) (RingHom.ext fun x => by
      show algebraMap (genField A) (SeparableClosure (genField A)) (fracIso A K ((fracIso A K).symm x)) =
        algebraMap (genField A) (SeparableClosure (genField A)) x
      rw [RingEquiv.apply_symm_apply])

attribute [local instance] tower isGaloisK

/-- An automorphism of `κ(η)^sep` over `K` is one over `κ(η) ≅ K`. -/
def toGal (τ : SeparableClosure (genField A) ≃ₐ[K] SeparableClosure (genField A)) : Gal (genPt A) :=
  AlgEquiv.ofRingEquiv (f := τ.toRingEquiv) (fun x => by
    obtain ⟨y, rfl⟩ := (fracIso A K).surjective x
    exact τ.commutes y)

end RamanujanPetersson.EtSheaves.UnramMain

end

end

-- ===== S4.Def_RP_EtCompact_CechH =====
section

/-!
# S4-EtCompact: Cech complexes with extra codegeneracies; fibres of Cech nerves (O8c (B), file C1)

* `Cech.ExtraCodeg X`: maps `h_n : X[n+1] ⟶ X[n]` of a cosimplicial module with `δ₀ ≫ h = 𝟙` and
  `δ_{j+1} ≫ h = h ≫ δ_j`; **`Cech.ExtraCodeg.exactAt_succ`**: then the alternating coface complex is exact in
  every degree `n + 1` (the contracting homotopy `d h + h d = 𝟙`).
* `Cech.fib_ext`, `Cech.exists_fib`: an element of `Φ.fiber` of a finite wide pullback is determined by, and can be
  built from, compatible projections (`Φ.fiber` preserves finite limits).
* `Cech.cons`: for a section `σ` of `Φ.fiber f`, prepending `σ (base x)` to `x`; `Cech.δ_zero_cons`,
  `Cech.δ_succ_cons`: the extra degeneracy identities on the fibres of `(Arrow.mk f).cechNerve`.
-/

set_option autoImplicit false

open CategoryTheory Limits AlgebraicTopology Opposite Simplicial

noncomputable section

namespace RamanujanPetersson.EtCompact.Cech

universe v u w

section Htpy

end Htpy

section Fib

variable {C : Type u} [Category.{v} C] [HasFiniteWidePullbacks C] (P : C ⥤ Type w)
  [PreservesFiniteLimits P] {V W : C} (f : V ⟶ W)

variable {P f} (σ : P.obj W → P.obj V) (hσ : ∀ w, P.map f (σ w) = w)

/-- Prepending `σ (base x)`: the extra degeneracy on the fibres of the Cech nerve. -/
def cons {n : ℕ} (x : P.obj (widePullback W (fun _ : Fin (n + 1) => V) (fun _ => f))) :
    P.obj (widePullback W (fun _ : Fin (n + 2) => V) (fun _ => f)) :=
  (exists_fib P f (consFun σ x) _ (consFun_spec σ hσ x)).choose

end Fib

end RamanujanPetersson.EtCompact.Cech

end

end

-- ===== S4.Def_RP_EtCompact_God =====
section

/-!
# S4-EtCompact: the god sheaf of an etale sheaf (O8c (B), file C2b)

For `F : EtSh Λ Y`, `god Λ F := ∏ₓ (x_*) (J_x)` with `J_x` an injective module containing the stalk `F_x`
(`x : Y`, geometric points `geomPtAt x`).
* `god Λ F` is injective; `godι Λ F : F ⟶ god Λ F` is a monomorphism.
* `cover_of_surjective`: a surjective etale arrow is a covering of the small etale site.
* **`god_cech_exactAt'`**: the Cech complex of a surjective etale arrow with values in `god Λ F` is exact in degrees
  `≥ 1`.
-/

set_option autoImplicit false

open CategoryTheory Limits AlgebraicGeometry AlgebraicTopology Opposite Simplicial
open RamanujanPetersson.EtSheaves

noncomputable section

namespace RamanujanPetersson.EtCompact.Cech

universe u

variable (Λ : Type u) [CommRing Λ] {Y : Scheme.{u}} (F : EtSh Λ Y)

/-- The embedding `F ⟶ god Λ F`. -/
def godι : F ⟶ god Λ F := Pi.lift fun x => godιx Λ F x

end RamanujanPetersson.EtCompact.Cech

end

end

-- ===== S4.Def_RP_EtCompact_CartanA =====
section

/-!
# S4-EtCompact: Cartan's lemma, sections part (O8c (B), file C5a)

`cechC Λ F f` is the Cech complex of the etale sheaf `F` along `f : V ⟶ W`; `CechExact Λ F` says it is exact in
degrees `≥ 1` for every surjective `f` between affine etale objects. For a short exact sequence
`0 → X₁ → X₂ → X₃ → 0` of etale sheaves:
* **`sections_surj`**: if `X₁` is Cech-exact, `X₂(T) → X₃(T)` is surjective for every affine `T`;
* **`cechExact_X₃`**: if `X₁` and `X₂` are Cech-exact, so is `X₃`.
-/

set_option autoImplicit false

open CategoryTheory Limits AlgebraicGeometry AlgebraicTopology Opposite Simplicial
open RamanujanPetersson.EtSheaves

noncomputable section

namespace RamanujanPetersson.EtCompact.Cech

universe u

variable (Λ : Type u) [CommRing Λ] {Y : Scheme.{u}}

variable {Λ}

section Nerve0

end Nerve0

section Sec

variable {S : ShortComplex (EtSh Λ Y)} (hS : S.ShortExact)

include hS in
/-- **Step 1 of Cartan's lemma**: sections of `X₂ → X₃` are surjective over affine objects. -/
theorem sections_surj (h1 : CechExact Λ S.X₁) (T : Y.Etale) [IsAffine T.left] :
    Function.Surjective (S.g.hom.app (op T)).hom := by
  intro q
  have hls : Sheaf.IsLocallySurjective S.g := (Sheaf.isLocallySurjective_iff_epi' (φ := S.g)).2 hS.epi_g
  have hR := Presheaf.imageSieve_mem Y.smallEtaleTopology S.g.hom q
  obtain ⟨ι, _, Sk, g, haff, hg, hcov⟩ := exists_affine_refine T _ hR
  choose t ht using hg
  have ht' : ∀ k, (S.g.hom.app (op (Sk k))).hom (t k) = (S.X₃.obj.map (g k).op).hom q := ht
  obtain ⟨p', hp'⟩ := cop_glue Sk S.X₂ t
  have hVaff : IsAffine (cop Sk).left := isAffine_cop Sk
  have hfV : Function.Surjective (copDesc g).left := copDesc_surjective g hcov
  have hgp : (S.g.hom.app (op (cop Sk))).hom p' = (S.X₃.obj.map (copDesc g).op).hom q := by
    refine sep_of_cover S.X₃ (copι Sk) (cop_cover Sk) _ _ fun k => ?_
    calc _ = (S.g.hom.app (op (Sk k))).hom ((S.X₂.obj.map (copι Sk k).op).hom p') := by
          rw [← ModuleCat.comp_apply, ← NatTrans.naturality, ModuleCat.comp_apply]
      _ = _ := by
          rw [hp' k, ht' k, ← ModuleCat.comp_apply, ← Functor.map_comp, ← op_comp, copι_desc]
  let fV := copDesc g
  let p0 : S.X₂.obj.obj (op (nv fV 0)) := (S.X₂.obj.map (pi0 fV).op).hom p'
  have hgp0 : (S.g.hom.app (op (nv fV 0))).hom p0 = (S.X₃.obj.map (base0 fV).op).hom q := by
    calc _ = (S.X₃.obj.map (pi0 fV).op).hom ((S.g.hom.app (op (cop Sk))).hom p') := by
          rw [← ModuleCat.comp_apply, NatTrans.naturality, ModuleCat.comp_apply]
      _ = _ := by
          rw [hgp, ← ModuleCat.comp_apply, ← Functor.map_comp, ← op_comp, pi0_arrow]
  have hd3 : (cd S.X₃ fV 0 1).hom ((S.X₃.obj.map (base0 fV).op).hom q) = 0 := by
    rw [cech_d0_apply, ← ModuleCat.comp_apply, ← ModuleCat.comp_apply, ← Functor.map_comp, ← Functor.map_comp,
      ← op_comp, ← op_comp, δ_base0, δ_base0, sub_self]
  have hc : (S.g.hom.app (op (nv fV 1))).hom ((cd S.X₂ fV 0 1).hom p0) = 0 := by
    rw [← cech_d_nat S.g fV 0 1 p0, hgp0, hd3]
  obtain ⟨a, ha⟩ := sec_exact hS (nv fV 1) _ hc
  have hda : (cd S.X₁ fV 1 2).hom a = 0 := by
    apply sec_inj hS (nv fV 2)
    rw [← cech_d_nat S.f fV 1 2 a, ha, map_zero, cd_cd]
  obtain ⟨b, hb⟩ := cech_exact_elt S.X₁ fV 0 1 2 rfl rfl (h1 fV hVaff inferInstance hfV 0) a hda
  have hx : (cd S.X₂ fV 0 1).hom (p0 - (S.f.hom.app (op (nv fV 0))).hom b) = 0 := by
    rw [map_sub, cech_d_nat S.f fV 0 1 b, hb, ha, sub_self]
  obtain ⟨p, hp⟩ := descend fV S.X₂ hfV _ hx
  refine ⟨p, sep_of_cover S.X₃ (fun _ : Unit => base0 fV) (cover_of_surjective _ (base0_surj fV hfV)) _ _
    fun _ => ?_⟩
  rw [← ModuleCat.comp_apply, ← NatTrans.naturality, ModuleCat.comp_apply, hp, map_sub, hgp0, sec_fg, sub_zero]

end Sec

end RamanujanPetersson.EtCompact.Cech

end

end

-- ===== S4.Def_RP_EtCompact_Germ =====
section

/-!
# S4-EtCompact: germs at the points `geomPtAt x` (O8c (B), file C6a)

* `etale_lqf`: etale morphisms are locally quasi-finite.
* `exists_fib_over`, `exists_lift_fib`: fibre points over a given point, lifts of fibre points along etale arrows.
* **`fiber_eq_of_pt`**: if `Gal x` is trivial, a fibre point of `geomPtAt x` is determined by its underlying point.
* `ux F x : F ⟶ x̄_* F_x̄` (the unit of the skyscraper adjunction), `ux_π_apply` (its components are the germs),
  `pi_ext`, `ux_eq_zero_iff`, `germ_map`.
* **`eq_zero_of_germs`**: a section all of whose germs vanish is zero.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open CategoryTheory Limits AlgebraicGeometry Opposite
open RamanujanPetersson.EtSheaves

noncomputable section

namespace RamanujanPetersson.EtCompact.Cech

universe u

section Fib

end Fib

section Germ

variable {Λ : Type u} [CommRing Λ] {Y : Scheme.{u}} (F : EtSh Λ Y)

/-- Sections with the same germs are equal. -/
theorem eq_of_germs {T : Y.Etale} (s s' : F.obj.obj (op T))
    (h : ∀ (x : Y) (a : (geomPtAt x).point.fiber.obj T),
      ((geomPtAt x).point.toPresheafFiber T a F.obj).hom s =
        ((geomPtAt x).point.toPresheafFiber T a F.obj).hom s') : s = s' := by
  refine sub_eq_zero.1 (eq_zero_of_germs F _ fun x a => ?_)
  rw [map_sub, h x a, sub_self]

end Germ

end RamanujanPetersson.EtCompact.Cech

end

end

-- ===== S4.Def_RP_EtCompact_CoInd =====
section

/-!
# S4-EtCompact, A1: co-induction from an open subgroup (group layer for `R²g_* = 0`)

`H ≤ G` a subgroup, `σ` a representation of `H` on `X`.

* `CoInd.sub H σ = {f : G → X | f (h g) = σ h (f g)}` with `G` acting by right translation (`CoInd.rep`);
* `CoInd.unit : X → CoInd` (`H`-equivariant, `unit_equivariant`); `CoInd.map` (functorial, `map_injective`,
  `map_unit`);
* `CoInd.counit : CoInd(Res ρ) → M` for a `G`-representation `ρ` and finitely many cosets (`counit_rep`:
  `G`-equivariant; `counit_unit`: `counit ∘ unit = id`);
* `CoInd.rep_isDiscrete`: co-induction from an open subgroup of finite index preserves discreteness;
  `IsDiscreteRep.comp_subtype`: restriction to a subgroup preserves it.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RamanujanPetersson.EtCompact.CoInd

attribute [local instance] Classical.propDecidable

variable {Λ : Type*} [CommRing Λ] {G : Type*} [Group G] (H : Subgroup G)

section Def

variable {X : Type*} [AddCommGroup X] [Module Λ X] (σ : Representation Λ H X)

theorem rep_apply (τ : G) (f : sub H σ) (g : G) :
    ((rep H σ τ f : sub H σ) : G → X) g = (f : G → X) (g * τ) := rfl

theorem unit_apply (x : X) (g : G) : ((unit H σ x : sub H σ) : G → X) g = unitFun H σ x g := rfl

theorem unit_apply_not_mem (x : X) {g : G} (hg : g ∉ H) : ((unit H σ x : sub H σ) : G → X) g = 0 :=
  dif_neg hg

theorem unit_equivariant (τ : H) (x : X) : unit H σ (σ τ x) = rep H σ (τ : G) (unit H σ x) :=
  Subtype.ext (funext fun g => by
    show unitFun H σ (σ τ x) g = unitFun H σ x (g * τ)
    by_cases hg : g ∈ H
    · have hgt : g * τ ∈ H := H.mul_mem hg τ.2
      rw [unitFun, unitFun, dif_pos hg, dif_pos hgt]
      show σ ⟨g, hg⟩ (σ τ x) = σ (⟨g, hg⟩ * τ) x
      rw [map_mul, Module.End.mul_apply]
    · have hgt : g * τ ∉ H := fun h' => hg (by simpa using H.mul_mem h' (H.inv_mem τ.2))
      rw [unitFun, unitFun, dif_neg hg, dif_neg hgt])

variable {Y : Type*} [AddCommGroup Y] [Module Λ Y] {σ} {σY : Representation Λ H Y}

variable (φ : X →ₗ[Λ] Y) (hφ : ∀ h : H, φ ∘ₗ σ h = σY h ∘ₗ φ)

theorem map_rep (τ : G) (f : sub H σ) : map H φ hφ (rep H σ τ f) = rep H σY τ (map H φ hφ f) := rfl

theorem map_unit (x : X) : map H φ hφ (unit H σ x) = unit H σY (φ x) := Subtype.ext (funext fun g => by
  show φ (unitFun H σ x g) = unitFun H σY (φ x) g
  unfold unitFun
  split_ifs with hg
  · exact LinearMap.congr_fun (hφ ⟨g, hg⟩) x
  · exact map_zero φ)

end Def

section Counit

variable {M : Type*} [AddCommGroup M] [Module Λ M] (ρ : Representation Λ G M)

variable [Fintype (RC H)]

theorem counit_rep (τ : G) (f : sub H (ρ.comp H.subtype)) :
    counit H ρ (rep H (ρ.comp H.subtype) τ f) = ρ τ (counit H ρ f) := by
  let e : RC H ≃ RC H := Quotient.congr (Equiv.mulRight τ) fun a b => by
    refine QuotientGroup.rightRel_apply.trans (Iff.trans ?_ QuotientGroup.rightRel_apply.symm)
    show b * a⁻¹ ∈ H ↔ b * τ * (a * τ)⁻¹ ∈ H
    rw [mul_inv_rev, ← mul_assoc, mul_inv_cancel_right]
  have he : ∀ c : RC H, e c = Quotient.mk (QuotientGroup.rightRel H) (c.out * τ) := fun c => by
    have h := Quotient.congr_mk (ra := QuotientGroup.rightRel H) (rb := QuotientGroup.rightRel H)
      (Equiv.mulRight τ) (fun a b => by
        refine QuotientGroup.rightRel_apply.trans (Iff.trans ?_ QuotientGroup.rightRel_apply.symm)
        show b * a⁻¹ ∈ H ↔ b * τ * (a * τ)⁻¹ ∈ H
        rw [mul_inv_rev, ← mul_assoc, mul_inv_cancel_right]) c.out
    rw [Quotient.out_eq] at h
    exact h
  rw [counit_apply, counit_apply, map_sum,
    ← Equiv.sum_comp e (fun c => ρ τ (ρ (c.out)⁻¹ ((f : G → M) c.out)))]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [rep_apply, term_eq H ρ f (e c) (c.out * τ) (he c).symm, ← Module.End.mul_apply, ← map_mul, mul_inv_rev,
    mul_inv_cancel_left]

theorem counit_unit (x : M) : counit H ρ (unit H (ρ.comp H.subtype) x) = x := by
  rw [counit_apply, Finset.sum_eq_single (Quotient.mk (QuotientGroup.rightRel H) 1)]
  · rw [term_eq H ρ _ _ 1 rfl]
    show ρ 1⁻¹ (unitFun H (ρ.comp H.subtype) x 1) = x
    rw [unitFun, dif_pos H.one_mem, inv_one]
    show ρ 1 (ρ 1 x) = x
    rw [map_one, Module.End.one_apply, Module.End.one_apply]
  · intro c _ hc
    have hnot : c.out ∉ H := fun hm => hc ((Quotient.out_eq c).symm.trans
      (Quotient.sound (QuotientGroup.rightRel_apply.2 (by simpa using hm))))
    rw [unit_apply_not_mem H _ x hnot, map_zero]
  · intro h
    exact absurd (Finset.mem_univ _) h

end Counit

section Disc

variable [TopologicalSpace G] [IsTopologicalGroup G]
variable {X : Type*} [AddCommGroup X] [Module Λ X]

/-- **Co-induction from an open subgroup of finite index preserves discreteness.** -/
theorem rep_isDiscrete [Finite (RC H)] (hH : IsOpen (H : Set G)) {σ : Representation Λ H X}
    (hσ : IsDiscreteRep σ) : IsDiscreteRep (rep H σ) := by
  intro f
  choose K hKo hK using fun c : RC H => hσ ((f : G → X) c.out)
  let U : RC H → Subgroup G := fun c => ((K c).map H.subtype).comap (MulAut.conj c.out).toMonoidHom
  have hU : ∀ c, IsOpen (U c : Set G) := fun c => by
    have h1 : IsOpen (((K c).map H.subtype : Subgroup G) : Set G) := by
      rw [Subgroup.coe_map]
      exact hH.isOpenEmbedding_subtypeVal.isOpenMap _ (hKo c)
    have h2 : Continuous fun τ : G => c.out * τ * (c.out)⁻¹ :=
      (continuous_const.mul continuous_id).mul continuous_const
    exact h2.isOpen_preimage _ h1
  refine ⟨⨅ c, U c, ?_, fun τ hτ => ?_⟩
  · rw [Subgroup.coe_iInf]
    exact isOpen_iInter_of_finite hU
  · refine Subtype.ext (funext fun g => ?_)
    show (f : G → X) (g * τ) = (f : G → X) g
    obtain ⟨h, hh⟩ := exists_out_eq H g
    have hτc : τ ∈ ((K (Quotient.mk (QuotientGroup.rightRel H) g)).map H.subtype).comap
        (MulAut.conj (Quotient.mk (QuotientGroup.rightRel H) g).out).toMonoidHom := Subgroup.mem_iInf.1 hτ _
    obtain ⟨k, hk, hk'⟩ := Subgroup.mem_map.1 (Subgroup.mem_comap.1 hτc)
    have hk2 : (k : G) = (Quotient.mk (QuotientGroup.rightRel H) g).out * τ *
        ((Quotient.mk (QuotientGroup.rightRel H) g).out)⁻¹ := hk'
    have hg : g = ((h⁻¹ : H) : G) * (Quotient.mk (QuotientGroup.rightRel H) g).out := by
      rw [hh, Subgroup.coe_inv, inv_mul_cancel_left]
    have hgτ : g * τ = ((h⁻¹ * k : H) : G) * (Quotient.mk (QuotientGroup.rightRel H) g).out := by
      rw [Subgroup.coe_mul, Subgroup.coe_inv, hk2, hh]
      group
    rw [hgτ, sub_apply, map_mul, Module.End.mul_apply, hK _ k hk, ← sub_apply, ← hg]

end Disc

end RamanujanPetersson.EtCompact.CoInd

end

end

-- ===== S4.Def_RP_EtCompact_RepExt =====
section

/-!
# S4-EtCompact, O9b part 2: extensions of `Λ` by a representation and 1-cocycles (pure algebra)

For `ρ : Representation Λ G M` and a 1-cocycle `c` (`IsCocycle ρ c`):
* `extRep ρ c hc` on `M × Λ`: `g • (m, a) = (ρ g m + a • c g, a)`; `M → M × Λ → Λ` is equivariant
  (`extRep_inl`, `extRep_snd`); `isOpen_ker_extRep`: open kernel if `ρ` has open kernel and `c` is locally constant;
* `exists_retraction_iff`: an equivariant retraction of `M → M × Λ` exists iff `c` is a coboundary;
* for an extension `0 → M →ⁱ E →ᵖ Λ → 0` of representations and `w ∈ E` with `p w = 1`: `extCocycle` is a cocycle
  (`isCocycle_extCocycle`), and `extIso : E ≃ₗ M × Λ` intertwines `ρE` with `extRep` (`extIso_equivariant`).
-/

set_option autoImplicit false

noncomputable section

namespace RamanujanPetersson.EtCompact

section RepExt

variable {Λ : Type*} [CommRing Λ] {G : Type*} [Group G] {M : Type*} [AddCommGroup M] [Module Λ M]
  (ρ : Representation Λ G M)

variable {ρ}

variable (ρ) (c : G → M)

variable {c}

theorem extRep_apply (hc : IsCocycle ρ c) (g : G) (v : M × Λ) :
    extRep ρ c hc g v = (ρ g v.1 + v.2 • c g, v.2) := rfl

theorem extRep_inl (hc : IsCocycle ρ c) (g : G) (m : M) :
    extRep ρ c hc g (LinearMap.inl Λ M Λ m) = LinearMap.inl Λ M Λ (ρ g m) := by
  rw [extRep_apply]
  simp

theorem extRep_snd (hc : IsCocycle ρ c) (g : G) (v : M × Λ) :
    LinearMap.snd Λ M Λ (extRep ρ c hc g v) = LinearMap.snd Λ M Λ v := rfl

/-- **Split iff coboundary.** -/
theorem exists_retraction_iff (hc : IsCocycle ρ c) :
    (∃ r : (M × Λ) →ₗ[Λ] M, r ∘ₗ LinearMap.inl Λ M Λ = LinearMap.id ∧
      ∀ g : G, r ∘ₗ extRep ρ c hc g = ρ g ∘ₗ r) ↔ ∃ m₀ : M, ∀ g : G, c g = ρ g m₀ - m₀ := by
  constructor
  · rintro ⟨r, hr, hreq⟩
    refine ⟨r (0, 1), fun g => ?_⟩
    have h1 := LinearMap.congr_fun (hreq g) (0, 1)
    simp only [LinearMap.comp_apply, extRep_apply, map_zero, one_smul, zero_add] at h1
    have h2 : r (c g, 1) = c g + r (0, 1) := by
      have : ((c g, 1) : M × Λ) = LinearMap.inl Λ M Λ (c g) + (0, 1) := by simp
      rw [this, map_add]
      rw [← LinearMap.comp_apply r (LinearMap.inl Λ M Λ), hr, LinearMap.id_apply]
    rw [h2] at h1
    rw [← h1]
    abel
  · rintro ⟨m₀, hm₀⟩
    refine ⟨LinearMap.fst Λ M Λ + LinearMap.smulRight (LinearMap.snd Λ M Λ) m₀, ?_, fun g => ?_⟩
    · refine LinearMap.ext fun m => ?_
      simp
    · refine LinearMap.ext fun v => ?_
      simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.fst_apply, LinearMap.smulRight_apply,
        LinearMap.snd_apply, extRep_apply, hm₀, map_add, map_smul]
      rw [smul_sub]
      abel

end RepExt

section FromExt

variable {Λ : Type*} [CommRing Λ] {G : Type*} [Group G] {M : Type*} [AddCommGroup M] [Module Λ M]
  {ρ : Representation Λ G M} {E : Type*} [AddCommGroup E] [Module Λ E] {ρE : Representation Λ G E}
  {i : M →ₗ[Λ] E} {p : E →ₗ[Λ] Λ}

variable (h : IsRepExt ρ ρE i p) (w : E) (hw : p w = 1)

theorem extIsoFun_i (m : M) : extIsoFun h w hw (i m) = LinearMap.inl Λ M Λ m := by
  have hp : p (i m) = 0 := by
    have : i m ∈ LinearMap.ker p := h.exact ▸ LinearMap.mem_range_self i m
    exact this
  refine Prod.ext (h.inj ?_) hp
  rw [i_extIsoFun_fst, hp, zero_smul, sub_zero]
  rfl

/-- **The extension is isomorphic to `extRep` of its cocycle** (equivariantly). -/
theorem extIsoFun_equivariant (g : G) (v : E) :
    extIsoFun h w hw (ρE g v) = extRep ρ _ (isCocycle_extCocycle h w) g (extIsoFun h w hw v) := by
  have hpv : p (ρE g v) = p v := by rw [← LinearMap.comp_apply p (ρE g), h.equiv_p g]
  refine Prod.ext (h.inj ?_) hpv
  rw [i_extIsoFun_fst, extRep_apply, map_add, map_smul, i_extCocycle, extIsoFun_snd, hpv,
    ← LinearMap.comp_apply i (ρ g), h.equiv_i g, LinearMap.comp_apply, i_extIsoFun_fst, map_sub, map_smul]
  rw [smul_sub]
  abel

theorem extIsoFun_bijective : Function.Bijective (extIsoFun h w hw) := by
  refine ⟨fun v v' hv => ?_, fun x => ⟨i x.1 + x.2 • w, ?_⟩⟩
  · have h1 := congrArg (fun y => i y.1) hv
    have h2 := congrArg Prod.snd hv
    simp only [i_extIsoFun_fst, extIsoFun_snd] at h1 h2
    rw [h2] at h1
    exact sub_left_injective h1
  · have hp : p (i x.1) = 0 := by
      have : i x.1 ∈ LinearMap.ker p := h.exact ▸ LinearMap.mem_range_self i x.1
      exact this
    have hs : p (i x.1 + x.2 • w) = x.2 := by rw [map_add, hp, map_smul, hw, smul_eq_mul, mul_one, zero_add]
    refine Prod.ext (h.inj ?_) hs
    rw [i_extIsoFun_fst, hs, add_sub_cancel_right]

end FromExt

end RamanujanPetersson.EtCompact

end

end

-- ===== S4.Def_RP_EtCompact_Ext1 =====
section

/-!
# S4-EtCompact, O9b part 1: `Ext¹` classes and extensions (any abelian category)

* `mk₀_injective`;
* **`extClass_eq_zero_iff`**: the class of a short exact `0 → X₁ → X₂ → X₃ → 0` vanishes iff `X₁ → X₂` has a
  retraction;
* **`exists_extClass_eq`** (enough injectives): every `e ∈ Ext¹(X₃, X₁)` is the class of a short exact sequence
  `0 → X₁ → P → X₃ → 0` (pull back an injective presentation of `X₁`).
-/

set_option autoImplicit false

open CategoryTheory Limits

noncomputable section

namespace RamanujanPetersson.EtCompact

universe w v u

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C]

open Abelian

section Pullback

variable [EnoughInjectives C] {X₁ X₃ : C}

variable (s : X₃ ⟶ cokernel (Injective.ι X₁))

/-- **Every class in `Ext¹(X₃, X₁)` is the class of a short exact sequence** `0 → X₁ → P → X₃ → 0`. -/
theorem exists_extClass_eq (e : Ext.{w} X₃ X₁ 1) :
    ∃ (s : X₃ ⟶ cokernel (Injective.ι X₁)), (pbSES_shortExact s).extClass (C := C) = e := by
  have hP := injPres_shortExact X₁
  obtain ⟨x₃, hx₃⟩ := Ext.covariant_sequence_exact₁ X₃ hP e (Ext.eq_zero_of_injective _) (zero_add 1)
  obtain ⟨s, rfl⟩ := (Ext.mk₀_bijective X₃ (cokernel (Injective.ι X₁))).2 x₃
  refine ⟨s, ?_⟩
  have := (pbSES_shortExact s).extClass_naturality hP (pbHom s)
  rw [pbHom_τ₁, pbHom_τ₃, Ext.comp_mk₀_id] at this
  rw [← hx₃]
  exact this

end Pullback

end RamanujanPetersson.EtCompact

end

end

-- ===== S4.Def_RP_EtSheaves_FVMap =====
section

/-!
# S4-EtSheaves, part O10e(ii): `V ↦ F_V` is a functor, compatible with the stalk isomorphisms

* `eqShMap`: a map `φ : S ⟶ S'` intertwining `a, b` with `a', b'` restricts to the equaliser subsheaves.
* `cMap f : V_X ⟶ W_X` (constant sheaf map), `cMap_constUnit`; `sMap f : SV V ⟶ SV W`.
* `FVMap f hf : F_V ⟶ F_W` for a `G`-equivariant `f : V →ₗ W`; `eT_FVMap`, `FVMap_unitFV`.
* `stalkFV_FVMap`, `stalkFVAt_FVMap`, `stalkFVAt_FVMap_hom`: under `stalkFVAt`, the stalk map of `FVMap f` is `f`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

namespace RamanujanPetersson.EtSheaves

section EqMap

universe u

variable {Λ : Type u} [CommRing Λ] {Z : Scheme.{u}}

variable {S S' : EtSh Λ Z} {ι : Type*} (a b : ι → (S ⟶ S)) (a' b' : ι → (S' ⟶ S')) (φ : S ⟶ S')
  (ha : ∀ i, a i ≫ φ = φ ≫ a' i) (hb : ∀ i, b i ≫ φ = φ ≫ b' i)

/-- **Functoriality of the equaliser subsheaf.** -/
def eqShMap : eqSh S a b ⟶ eqSh S' a' b' :=
  ObjectProperty.homMk
    { app := fun U => ModuleCat.ofHom (eqShMapLin a b a' b' φ ha hb U.unop)
      naturality := fun _ _ f => ModuleCat.hom_ext (LinearMap.ext fun s => Subtype.ext
        (app_map φ f.unop s.1)) }

end EqMap

namespace TorSec

attribute [local instance] GalCover.ring GalCover.dom GalCover.alg GalCover.inj GalCover.fin GalCover.grp GalCover.fG GalCover.act GalCover.gal

end TorSec

end RamanujanPetersson.EtSheaves

end

end

-- ===== S4.Def_RP_EtCompact_KumDec =====
section

/-!
# S4-EtCompact, part 46: every finite-image Galois character is a sum of Kummer characters (F3 of plan v5)

Setting of `Def_RP_Kummer_Gal`: fields `K ⊆ E`, a subgroup `Γ ≤ Aut_K(E)`, a primitive `N`-th root of unity `ζ` fixed
by `Γ`, and `E` containing all `N`-th roots of its nonzero elements.

* `kchar_level`: level change, `kchar_d(α) σ = kchar_N(β) σ mod d` when `β ^ (N / d) = α`;
* `exists_kchar_lift`: every locally constant additive `c : Γ → ZMod d` (`d ∣ N`) is `kchar_N(β) mod d`;
* **`exists_kdec`**: every locally constant additive `χ : Γ → Λ` with finite image (`N • Λ = 0`) is
  `σ ↦ ∑ i, (kchar_N (β i) σ).val • e i` for finitely many radicals `β i` (structure theorem for the finite group
  `χ(Γ)`, then `exists_kchar_lift` on each cyclic factor).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace RamanujanPetersson.EtCompact.KumDec

open RamanujanPetersson.Kummer

noncomputable section

variable {K E : Type} [Field K] [Field E] [Algebra K E] {Γ : Subgroup (E ≃ₐ[K] E)}

/-- **F3 (KumDec)**: a locally constant additive character with finite image into an `N`-torsion group is a finite
sum of Kummer characters of level `N` times fixed elements. -/
theorem exists_kdec {Λ : Type*} [AddCommGroup Λ] {N : ℕ} [NeZero N] {ζ : E} (hζ : IsPrimitiveRoot ζ N)
    (hζΓ : ∀ σ ∈ Γ, σ ζ = ζ) (hroot : ∀ x : E, x ≠ 0 → ∃ y : E, y ^ N = x)
    (hΛ : ∀ x : Λ, N • x = 0) (χ : Γ → Λ) (hχ : ∀ σ τ, χ (σ * τ) = χ σ + χ τ)
    (hχc : IsLocallyConstant χ) (hfin : (Set.range χ).Finite) :
    ∃ (ι : Type) (_ : Fintype ι) (β : ι → Eˣ) (e : ι → Λ), (∀ i, β i ∈ rad Γ N) ∧
      ∀ σ, χ σ = ∑ i, (kchar hζ (β i) σ).val • e i := by
  classical
  have h1 : χ 1 = 0 := by
    have h := hχ 1 1
    rw [mul_one] at h
    exact (add_eq_left.mp h.symm)
  let F : AddSubgroup Λ :=
    { carrier := Set.range χ
      add_mem' := by
        rintro _ _ ⟨σ, rfl⟩ ⟨τ, rfl⟩
        exact ⟨σ * τ, hχ σ τ⟩
      zero_mem' := ⟨1, h1⟩
      neg_mem' := by
        rintro _ ⟨σ, rfl⟩
        refine ⟨σ⁻¹, ?_⟩
        have h := hχ σ⁻¹ σ
        rw [inv_mul_cancel, h1] at h
        exact eq_neg_of_add_eq_zero_left h.symm }
  have : Finite F := hfin.to_subtype
  have mem : ∀ σ, χ σ ∈ F := fun σ => Set.mem_range_self σ
  obtain ⟨ι, hι, p, hp, ex, ⟨φ⟩⟩ := AddCommGroup.equiv_directSum_zmod_of_finite F
  have hdne : ∀ i, NeZero (p i ^ ex i) := fun i => ⟨pow_ne_zero _ (hp i).ne_zero⟩
  let ofi : ∀ i, ZMod (p i ^ ex i) →+ DirectSum ι (fun i => ZMod (p i ^ ex i)) := fun i => DirectSum.of (fun i => ZMod (p i ^ ex i)) i
  let g : ι → Λ := fun i => F.subtype (φ.symm (ofi i 1))
  have hof : ∀ i (n : ℕ), n • ofi i 1 = ofi i (n : ZMod (p i ^ ex i)) := fun i n => by
    rw [← map_nsmul, nsmul_eq_mul, mul_one]
  have hdN : ∀ i, p i ^ ex i ∣ N := by
    intro i
    have e1 : φ.symm (N • ofi i 1) = 0 := by
      apply Subtype.ext
      rw [map_nsmul]
      exact hΛ _
    rw [map_eq_zero_iff φ.symm φ.symm.injective, hof] at e1
    have e2 : ((N : ℕ) : ZMod (p i ^ ex i)) = 0 :=
      DirectSum.of_injective (β := fun i => ZMod (p i ^ ex i)) i (e1.trans (map_zero _).symm)
    exact (ZMod.natCast_eq_zero_iff N _).mp e2
  let c : ∀ i, Γ → ZMod (p i ^ ex i) := fun i σ =>
    (fun l : Λ => if h : l ∈ F then φ ⟨l, h⟩ i else 0) (χ σ)
  have hcv : ∀ i σ, c i σ = φ ⟨χ σ, mem σ⟩ i := fun i σ => dif_pos (mem σ)
  have key : ∀ i, ∃ β ∈ rad Γ N, ∀ σ : Γ, c i σ = (((kchar hζ β σ).val : ℕ) : ZMod (p i ^ ex i)) := by
    intro i
    have := hdne i
    refine exists_kchar_lift (hdN i) hζ hζΓ hroot (c i) (hχc.comp (fun l : Λ => if h : l ∈ F then φ ⟨l, h⟩ i else 0)) (fun σ τ => ?_)
    rw [hcv, hcv, hcv]
    have e : (⟨χ (σ * τ), mem _⟩ : F) = ⟨χ σ, mem σ⟩ + ⟨χ τ, mem τ⟩ := Subtype.ext (hχ σ τ)
    rw [e, map_add, DirectSum.add_apply]
  choose β hβ hβc using key
  refine ⟨ι, hι, β, g, hβ, fun σ => ?_⟩
  have e0 : χ σ = F.subtype (φ.symm (φ ⟨χ σ, mem σ⟩)) := by
    rw [AddEquiv.symm_apply_apply]
    rfl
  rw [e0, ← DirectSum.sum_univ_of (φ ⟨χ σ, mem σ⟩), map_sum, map_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [← hcv i σ, hβc i σ]
  show F.subtype (φ.symm (ofi i _)) = _
  rw [← hof, map_nsmul, map_nsmul]

end

end RamanujanPetersson.EtCompact.KumDec


end

-- ===== S4.Def_RP_EtCompact_FixFld =====
section

/-!
# S4-EtCompact, part 47: elements fixed by the stabiliser of an embedding (F4a of plan v5)

`A` a domain with fraction field `K`, `Ω/K` Galois, `B` an `A`-algebra and `φ : B →ₐ[A] Ω`.

* **`exists_mul_eq_of_fixed`**: if `x ∈ Ω` is fixed by every `σ ∈ Gal(Ω/K)` with `σ ∘ φ = φ`, then `x * s = φ c` for
  some `c ∈ B` and `0 ≠ s ∈ A` (the fixed field of the stabiliser is `K(φ B) = K[φ B]`, by infinite Galois theory
  and algebraicity);
* `algebraMap_ne_zero`: `s ≠ 0` in `A` stays nonzero in `Ω`;
* `exists_pow_eq_of_fixed`: a unit `β` whose `N`-th power is so fixed becomes, after multiplying by some `0 ≠ s ∈ A`,
  an `N`-th root of an element of `φ B`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace RamanujanPetersson.EtCompact.FixFld

variable {A K Ω B : Type*} [CommRing A] [IsDomain A] [Field K] [Algebra A K] [IsFractionRing A K]
  [Field Ω] [Algebra K Ω] [Algebra A Ω] [IsScalarTower A K Ω] [CommRing B] [Algebra A B]

/-- A unit whose `N`-th power is fixed by the stabiliser of `φ` becomes, after multiplying by some `0 ≠ s ∈ A`,
an `N`-th root of some `φ c`. -/
theorem exists_pow_eq_of_fixed [IsGalois K Ω] (φ : B →ₐ[A] Ω) (n : ℕ) (β : Ω)
    (hβ : ∀ σ : Ω ≃ₐ[K] Ω, (∀ c, σ (φ c) = φ c) → σ (β ^ (n + 1)) = β ^ (n + 1)) :
    ∃ c : B, ∃ s : A, s ≠ 0 ∧ (β * algebraMap A Ω s) ^ (n + 1) = φ c := by
  obtain ⟨c, s, hs, h⟩ := exists_mul_eq_of_fixed (K := K) φ _ hβ
  refine ⟨c * algebraMap A B (s ^ n), s, hs, ?_⟩
  rw [map_mul, φ.commutes, ← h, mul_pow, pow_succ (algebraMap A Ω s), map_pow]
  ring

end RamanujanPetersson.EtCompact.FixFld


end

-- ===== S4.Def_RP_EtCompact_FibMk =====
section

/-!
# S4-EtCompact, B1b: fibre points from embeddings, and finite fixing sets

`A` a domain, `g = gen A`, `x0`, `Ω = κ(x0)^sep` (an `A`-algebra), `B` étale over `A`.

* **`fibOf ψ : Fib A B`** for an `A`-algebra map `ψ : B →ₐ[A] Ω` (the lift `Spec Ω → Spec B ×_U Y`),
  `phi_fibOf`, **`phiB_fibOf`**: `φ_(fibOf ψ) = ψ`;
* **`fib_ext`**: fibre points with the same `φ` are equal;
* **`exists_fin_fix`**: every stalk element is fixed by all `σ` fixing some finite `T ⊆ κ(x)^sep` pointwise.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

namespace RamanujanPetersson.EtCompact.FibMk

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact.GenFrac RamanujanPetersson.EtCompact.LT

section Fin

end Fin

variable {A : Type} [CommRing A] [IsDomain A] {B : Type} [CommRing B] [Algebra A B] [Algebra.Etale A B]

theorem cond (ψ : B →ₐ[A] SeparableClosure (κ0 A)) :
    Spec.map (CommRingCat.ofHom ψ.toRingHom) ≫ (specEt A B).hom = (geomPtAt (x0 A)).pt ≫ gen A := by
  refine Eq.trans ?_ (Spec.map_preimage ((geomPtAt (x0 A)).pt ≫ gen A))
  rw [preimage_pt]
  refine (Spec.map_comp _ _).symm.trans (congrArg Spec.map ?_)
  exact CommRingCat.hom_ext ψ.comp_algebraMap

end RamanujanPetersson.EtCompact.FibMk

end

end

-- ===== S4.Def_RP_EtCompact_GPtIso =====
section

/-!
# S4-EtCompact, B1d: isomorphic geometric points, and the generic point through `g`

* `ptIso e`: an isomorphism `Over.mk s.pt ≅ Over.mk t.pt` of geometric points gives an isomorphism of points of the
  small étale site; `epi_of_ptIso`: stalk maps are epi together;
* `overIsoGeomPtAt`: a geometric point `Spec Ω' → Spec κ(x) → X` with `Ω'` separable over `κ(x)` is isomorphic
  to `geomPtAt x` (`IsSepClosure.equiv`);
* **`genPtIso A`**: `geomPtAt η ≅ comapPt g (geomPtAt x0)` for `g = gen A : Spec κ(η) ⟶ Spec A`;
* **`isZero_stalk_cokernel`**: the stalk of `coker φ` at `η` vanishes when `φ` is epi on the `comapPt` stalks.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

namespace RamanujanPetersson.EtCompact.GPtIso

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact.GenFrac

universe u

section General

end General

section Gen

variable (A : Type) [CommRing A] [IsDomain A]

/-- **The two geometric points at `η`**: `geomPtAt η ≅ comapPt g (geomPtAt x0)`. -/
def genPtIso : (geomPtAt (GenBr.genPt A)).point ≅ comapPt (gen A) (geomPtAt (x0 A)) :=
  (ptIso (overIsoGeomPtAt (GenBr.genPt A) ((geomPtAt (x0 A)).map (gen A)) _ (pt_map_gen A) (sep_gen A))).symm ≪≫
    comapPtIso (gen A) (geomPtAt (x0 A))

variable {A} {Λ : Type} [CommRing Λ]

/-- **B1d**: the stalk of `coker φ` at `η` vanishes if `φ` is epi on the stalks at `comapPt g x̄0`. -/
theorem isZero_stalk_cokernel {F G : EtSh Λ (Spec (CommRingCat.of A))} (φ : F ⟶ G)
    (h : Epi ((comapPt (gen A) (geomPtAt (x0 A))).sheafFiber.map φ)) :
    IsZero (stalk Λ (cokernel φ) (GenBr.genPt A)) :=
  isZero_cokernel Λ (geomPtAt (GenBr.genPt A)) φ (epi_of_ptIso Λ (genPtIso A) φ h)

end Gen

end RamanujanPetersson.EtCompact.GPtIso

end

end

-- ===== S4.Def_RP_EtCompact_Shrink =====
section

/-!
# S4-EtCompact: shrinking a neighbourhood of a germ (O8c (B), file C6c1)

* `opn W U`, `opnι W U`: the open etale sub-object of `W` on an open `U ⊆ W`.
* **`exists_shrink`**: for `F` with stalks vanishing at non-closed points (`Y` locally noetherian), a closed point
  `x`, a fibre point `a` of `x̄` over `T` and a germ `m ∈ F_x̄`, there is an etale neighbourhood `g : W ⟶ T` of `a`
  (fibre point `b`) and `z ∈ F(W)` with germ `m` at `b`, all other germs of `z` zero, and `fpt b` the only point
  of `W` over `fpt a`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open CategoryTheory Limits AlgebraicGeometry Opposite TopologicalSpace
open RamanujanPetersson.EtSheaves

noncomputable section

namespace RamanujanPetersson.EtCompact.Cech

universe u

section Opn

end Opn

variable {Λ : Type u} [CommRing Λ] {Y : Scheme.{u}} (F : EtSh Λ Y)

/-- **Shrinking**: a neighbourhood of a germ on which the section is supported at one point only. -/
theorem exists_shrink [IsLocallyNoetherian Y] (hF : ∀ y : Y, ¬ IsClosed ({y} : Set Y) → IsZero (Mx F y))
    (x : Y) (hx : IsClosed ({x} : Set Y)) {T : Y.Etale} (a : (geomPtAt x).point.fiber.obj T) (m : Mx F x) :
    ∃ (W : Y.Etale) (g : W ⟶ T) (b : (geomPtAt x).point.fiber.obj W) (z : F.obj.obj (op W)),
      (geomPtAt x).point.fiber.map g b = a ∧ ((geomPtAt x).point.toPresheafFiber W b F.obj).hom z = m ∧
      (∀ (y : Y) (c : (geomPtAt y).point.fiber.obj W), fpt y c ≠ fpt x b →
        ((geomPtAt y).point.toPresheafFiber W c F.obj).hom z = 0) ∧
      ∀ v : W.left, g.left v = fpt x a → v = fpt x b := by
  -- a representative of `m` over `T`
  obtain ⟨W0, b0, z0, hz0⟩ := (geomPtAt x).point.toPresheafFiber_jointly_surjective m
  let e1 : (geomPtAt x).point.fiber.Elements := ⟨W0, b0⟩
  let e2 : (geomPtAt x).point.fiber.Elements := ⟨T, a⟩
  let h1 := IsCofiltered.minToLeft e1 e2
  let h2 := IsCofiltered.minToRight e1 e2
  let W1 : Y.Etale := (IsCofiltered.min e1 e2).1
  let b1 : (geomPtAt x).point.fiber.obj W1 := (IsCofiltered.min e1 e2).2
  have hb1 : (geomPtAt x).point.fiber.map h1.1 b1 = b0 := h1.2
  have hb1' : (geomPtAt x).point.fiber.map h2.1 b1 = a := h2.2
  let z1 : F.obj.obj (op W1) := (F.obj.map h1.1.op).hom z0
  have hz1 : ((geomPtAt x).point.toPresheafFiber W1 b1 F.obj).hom z1 = m := by
    rw [germ_map, hb1]
    exact hz0
  -- an affine neighbourhood
  obtain ⟨_, ⟨V, hV, rfl⟩, hwV, -⟩ :=
    W1.left.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ (fpt x b1)) isOpen_univ
  obtain ⟨b2, hb2, -⟩ := exists_lift_fib (opnι W1 V) x b1 (⟨fpt x b1, hwV⟩ : V) rfl
  have : IsAffine (opn W1 V).left := hV
  let W2 : Y.Etale := opn W1 V
  let z2 : F.obj.obj (op W2) := (F.obj.map (opnι W1 V).op).hom z1
  let g2 : W2 ⟶ T := opnι W1 V ≫ h2.1
  have hg2 : (geomPtAt x).point.fiber.map g2 b2 = a := by
    rw [Functor.map_comp_apply, hb2, hb1']
  have hz2 : ((geomPtAt x).point.toPresheafFiber W2 b2 F.obj).hom z2 = m := by
    rw [germ_map, hb2, hz1]
  -- remove the other support points and the other points over `fpt a`
  let A : Set W2.left := supp F z2 ∪ g2.left ⁻¹' {fpt x a}
  have hAx : ∀ v ∈ g2.left ⁻¹' {fpt x a}, W2.hom v = x := by
    intro v hv
    rw [← MorphismProperty.Over.w g2, Scheme.Hom.comp_apply, Set.mem_preimage.1 hv, fib_over]
  have hAcl : ∀ v ∈ A, IsClosed ({v} : Set W2.left) := by
    rintro v (hv | hv)
    · exact isClosed_pt v (isClosed_of_mem_supp F hF z2 hv)
    · exact isClosed_pt v (by rw [hAx v hv]; exact hx)
  have hAfin : A.Finite :=
    (finite_supp F hF z2).union ((finite_preimage_closed W2 x hx).subset fun v hv => hAx v hv)
  let A' : Set W2.left := A \ {fpt x b2}
  have hA'cl : IsClosed A' := by
    have hA'fin : A'.Finite := hAfin.subset Set.sdiff_subset
    have := hA'fin.isClosed_biUnion (f := fun v => ({v} : Set W2.left)) fun v hv => hAcl v hv.1
    rwa [Set.biUnion_of_singleton] at this
  let O : W2.left.Opens := ⟨A'ᶜ, hA'cl.isOpen_compl⟩
  have hwO : fpt x b2 ∈ O := fun h => h.2 rfl
  obtain ⟨b3, hb3, hb3'⟩ := exists_lift_fib (opnι W2 O) x b2 (⟨fpt x b2, hwO⟩ : O) rfl
  have hw3 : (opnι W2 O).left (fpt x b3) = fpt x b2 := by rw [hb3']; rfl
  have key : ∀ v : (opn W2 O).left, (opnι W2 O).left v ∈ A → v = fpt x b3 := by
    intro v hv
    refine opnι_injective W2 O ?_
    rw [hw3]
    by_contra hne
    exact opnι_mem W2 O v ⟨hv, hne⟩
  refine ⟨opn W2 O, opnι W2 O ≫ g2, b3, (F.obj.map (opnι W2 O).op).hom z2, ?_, ?_, ?_, ?_⟩
  · rw [Functor.map_comp_apply, hb3, hg2]
  · rw [germ_map, hb3, hz2]
  · intro y c hc
    rw [germ_map]
    refine germ_eq_zero_of_not_mem_supp F z2 y _ fun hs => hc ?_
    exact key (fpt y c) (Or.inl hs)
  · intro v hv
    exact key v (Or.inr hv)

end RamanujanPetersson.EtCompact.Cech

end

end

-- ===== S4.Def_RP_EtCompact_GenUnit =====
section

/-!
# S4-EtCompact, D1: the unit `F ⟶ g_* g^* F` is an isomorphism at the generic point

`A` an integrally closed domain, `g = gen A : Y = Spec κ(η) ⟶ U = Spec A`, `x̄0 = geomPtAt x0`,
`Ψ = comapPt g x̄0`.

* `eq_zero_of_germ_std`: a section over `g^*(Spec S)` (`S ⊆ Ω` standard étale with one generic prime) whose germ at
  `fibOf S` vanishes is zero (one Galois orbit on the fibre);
* **`pushFib_injective`**: the base-change map `ρ_M : (g_* M)_Ψ ⟶ M_x̄0` is injective (spread a vanishing
  neighbourhood out over `A` with `StdSub.exists_sub`);
* **`isIso_stalk_unit`**: `(η_F)_Ψ` is an isomorphism (`comapIso_hom_app`: `β_F = (η_F)_Ψ ≫ ρ_{g^*F}`);
* `isZero_stalk_kernel_unit`, `isZero_stalk_cokernel_unit`: kernel and cokernel of `η_F` vanish at `η`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

namespace RamanujanPetersson.EtCompact.GenUnit

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact.GenFrac RamanujanPetersson.EtCompact.LT
  RamanujanPetersson.EtCompact.FibMk

variable {A : Type} [CommRing A] [IsDomain A] [IsIntegrallyClosed A] {Λ : Type} [CommRing Λ]

omit [IsIntegrallyClosed A] in
theorem mono_genPt {F G : EtSh Λ (Spec (CommRingCat.of A))} (φ : F ⟶ G)
    (h : Mono ((comapPt (gen A) (geomPtAt (x0 A))).sheafFiber.map φ)) :
    Mono ((geomPtAt (GenBr.genPt A)).point.sheafFiber.map φ) := by
  have w := (ptIsoSheafFiber Λ (GPtIso.genPtIso A)).hom.naturality φ
  have h1 : Mono ((comapPt (gen A) (geomPtAt (x0 A))).sheafFiber.map φ ≫
      (ptIsoSheafFiber Λ (GPtIso.genPtIso A)).hom.app G) := mono_comp _ _
  rw [w] at h1
  have e : (geomPtAt (GenBr.genPt A)).point.sheafFiber.map φ =
      inv ((ptIsoSheafFiber Λ (GPtIso.genPtIso A)).hom.app F) ≫
        ((ptIsoSheafFiber Λ (GPtIso.genPtIso A)).hom.app F ≫ (geomPtAt (GenBr.genPt A)).point.sheafFiber.map φ) := by
    rw [IsIso.inv_hom_id_assoc]
  rw [e]
  exact mono_comp _ _

end RamanujanPetersson.EtCompact.GenUnit

end

end

-- ===== S4.Def_RP_EtArtinVan_Desc1 =====
section

/-!
# S4-EtArtinVan, part `Desc1`: a finite extension of `k(X)` descends to a finite field of constants

`k` is algebraic over a field `Fp`; `Ω = (k(X))^alg`, `x = X ∈ Ω`. For an intermediate field `E ⊆ k`:
* `transcendental_xO`: `x` is transcendental over `E`; `ratE E : E(X) →ₐ[E] Ω`, `X ↦ x`;
* `ratE_poly`: `ratE` agrees with `k(X) → Ω` on polynomials with coefficients in `E`;
* `exists_level`: every polynomial over `k(X)` has its image in `Ω[X]` lifted to `E(X)` for a finite `E / Fp`;
* `exists_desc`: a finite separable `L / k(X)` inside `Ω` is `k(X)⟮α⟯` with `α` a root of a monic separable
  polynomial over `E(X)`, `E / Fp` finite.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Polynomial IntermediateField

namespace RamanujanPetersson.EtArtinVan.Desc

variable {Fp : Type} [Field Fp] {k : Type} [Field k] [Algebra Fp k]

/-- **Finite level**: the image in `Ω[X]` of a polynomial over `k(X)` lifts to `E(X)`, `E / Fp` finite. -/
theorem exists_level [Algebra.IsAlgebraic Fp k] (P : (RatFunc k)[X]) :
    ∃ E : IntermediateField Fp k, FiniteDimensional Fp E ∧
      P.map (algebraMap (RatFunc k) (AlgebraicClosure (RatFunc k))) ∈ Polynomial.lifts (ratE E).toRingHom := by
  classical
  let S : Finset k := P.support.biUnion fun n => (P.coeff n).num.coeffs ∪ (P.coeff n).denom.coeffs
  refine ⟨IntermediateField.adjoin Fp (S : Set k), IntermediateField.finiteDimensional_adjoin
    (fun x _ => Algebra.IsIntegral.isIntegral x), ?_⟩
  rw [Polynomial.lifts_iff_coeff_lifts]
  intro n
  rw [coeff_map]
  by_cases hn : n ∈ P.support
  · have hmem : ∀ q : k[X], q.coeffs ⊆ S → ∀ m, q.coeff m ∈ IntermediateField.adjoin Fp (S : Set k) := by
      intro q hqS m
      by_cases hm : q.coeff m = 0
      · rw [hm]; exact zero_mem _
      · exact IntermediateField.subset_adjoin Fp _ (Finset.mem_coe.2 (hqS (coeff_mem_coeffs hm)))
    have hsub1 : (P.coeff n).num.coeffs ⊆ S := fun z hz =>
      Finset.mem_biUnion.2 ⟨n, hn, Finset.mem_union_left _ hz⟩
    have hsub2 : (P.coeff n).denom.coeffs ⊆ S := fun z hz =>
      Finset.mem_biUnion.2 ⟨n, hn, Finset.mem_union_right _ hz⟩
    exact mem_range_ratE _ (hmem _ hsub1) (hmem _ hsub2)
  · rw [Polynomial.notMem_support_iff.1 hn, map_zero]
    exact ⟨0, map_zero _⟩

end RamanujanPetersson.EtArtinVan.Desc


end


