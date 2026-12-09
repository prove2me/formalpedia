-- Prove2me | Definitions.hex_1d.hex_61.Def_RPLib_FX_EtH2W_002
-- name    : RPLib_FX_EtH2W_002
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-09T07:02:03.786936+00:00
-- url     : https://prove2.me/theorems/1d614bd0-fbb4-5730-87f2-a93890d21d4b
-- title:
--   H^2_c vanishing on the affine line for sheaves wild at infinity, library file 002
-- statement:
--   File 002 of the library for the vanishing of $H^2_c$ on the affine line under wild ramification at infinity: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtSheaves_HomConst`: S4-EtSheaves, part 8: the internal Hom out of a constant sheaf
--   * `S4.Def_RP_EtCompact_Coh`: S4-EtCompact, part 3: etale cohomology as `Ext` from the constant sheaf
--   * `S4.Def_RP_EtCompact_P1`: S4-EtCompact, part 11: the projective line `P^1_K = Proj K[X₀, X₁]` (O6, explicit compactifications)
--   * `S4.Def_RP_EtSheaves_CutSet`: S4-EtSheaves, part 21: `F_S` for a subset `S`
--   * `S4.Def_RP_EtCompact_Pres`: S4-EtCompact, part 8: presentations and the set-indexed `H^*_c`
--   * `S4.Def_RP_EtCompact_Cpt`: S4-EtCompact, part 9: compactifications, `R^n f_!` and `H^n_c` (O6, first part)
--   * `S4.Def_RP_EtCompact_A1`: S4-EtCompact, part 12: the affine line inside `P^1` (O6, explicit compactifications)
--   * `S4.Def_RP_EtCompact_P1Pts`: S4-EtCompact, part 27: points of `P^1_K` (O8a, file 1)
--   * `S4.Def_RP_EtCompact_Spread`: S4-EtCompact, O9b part 6a: an extension of `Λ_X` by a lisse sheaf is lisse
--   * `S4.Def_RP_EtCompact_P1Cover`: S4-EtCompact, part 33: the second chart of `P^1` and `H^1(P^1, Λ)` from `H^1(A^1, Λ)` (O8b, file 3)
--   * `S4.Def_RP_EtCompact_CurveAll`: S4-EtCompact, D2 (O7, curve part): `H^(n+3) = 0` on `A¹`, `G_m` for every sheaf; `H^(n+4)(P¹, -) = 0`
--   * `S4.Def_RP_EtCompact_ExtInj`: S4-EtCompact, E1a (O7b): extending sections of point-supported sheaves along injective étale arrows
--   * `S4.Def_RP_EtCompact_StkTr`: S4-EtCompact, E2 (O7b): stalks along an open immersion
--   * `S4.Def_RP_EtCompact_GalTr`: S4-EtCompact (b3a): Galois actions on stalks along etale maps and isomorphisms of geometric points
--   * `S4.Def_RP_EtCompact_RelFull`: S4-EtCompact (b2) C4d-1/2: sections with prescribed generic germs over one etale `V` (relative fullness)
--
--   **Formalization note.** One file of a library formalizing the vanishing $H^2_c(\mathbb{A}^1_k, G) = 0$ for a lisse étale sheaf $G$ of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`; `IsLisse`) on the affine line over an algebraically closed field $k$ algebraic over a finite field, $\ell^m \Lambda = 0$ with $\ell$ invertible in $k$, when the generic stalk of $G$ has no nonzero vector fixed by the absolute wild inertia at $\infty$: compact supports through the chart $\mathbb{A}^1_k \subset \mathbb{P}^1_k$ ($H^n_c = \operatorname{Ext}^n(\Lambda_{\mathbb{P}^1}, j_! G)$), specialization maps and Galois actions on stalks, the absolute wild inertia subgroup at a closed point, and the local vanishing at $\infty$. It builds on `RPLib_F2_*`, `RPLib_FX_GOSC_*` and `RPLib_FX_EtArtinVan_*`. The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   M. Artin, A. Grothendieck, J.-L. Verdier, SGA 4, Exposé IX (constructible sheaves) and Exposé X (cohomological dimension of curves), Lecture Notes in Math. 305, Springer (1973); P. Deligne, SGA 4 1/2, Sommes trigonométriques; N. Katz, Gauss Sums, Kloosterman Sums, and Monodromy Groups, Chapter 1 (breaks and Swan conductors)

import Mathlib
import Definitions.hex_c6.hex_c7.Def_RPLib_FX_EtArtinVan_026

/-!
# H^2_c on the affine line under wild ramification at infinity, library file 002

Declarations of the formalization of H^2_c(A^1_k, G) = 0 for lisse étale sheaves G of Λ-modules on the
affine line over an algebraically closed field k algebraic over a finite field (l^m Λ = 0, l invertible
in k) whose generic stalk has no nonzero vector fixed by the absolute wild inertia at infinity: compact
supports through the chart of P^1, specialization and Galois action on stalks, the absolute wild inertia
subgroup, and the local vanishing at infinity, re-hosted declaration by declaration from the library
modules below, on top of RPLib_F2_*, RPLib_FX_GOSC_* and RPLib_FX_EtArtinVan_*. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_EtSheaves_HomConst`: S4-EtSheaves, part 8: the internal Hom out of a constant sheaf
* `S4.Def_RP_EtCompact_Coh`: S4-EtCompact, part 3: etale cohomology as `Ext` from the constant sheaf
* `S4.Def_RP_EtCompact_P1`: S4-EtCompact, part 11: the projective line `P^1_K = Proj K[X₀, X₁]` (O6, explicit compactifications)
* `S4.Def_RP_EtSheaves_CutSet`: S4-EtSheaves, part 21: `F_S` for a subset `S`
* `S4.Def_RP_EtCompact_Pres`: S4-EtCompact, part 8: presentations and the set-indexed `H^*_c`
* `S4.Def_RP_EtCompact_Cpt`: S4-EtCompact, part 9: compactifications, `R^n f_!` and `H^n_c` (O6, first part)
* `S4.Def_RP_EtCompact_A1`: S4-EtCompact, part 12: the affine line inside `P^1` (O6, explicit compactifications)
* `S4.Def_RP_EtCompact_P1Pts`: S4-EtCompact, part 27: points of `P^1_K` (O8a, file 1)
* `S4.Def_RP_EtCompact_Spread`: S4-EtCompact, O9b part 6a: an extension of `Λ_X` by a lisse sheaf is lisse
* `S4.Def_RP_EtCompact_P1Cover`: S4-EtCompact, part 33: the second chart of `P^1` and `H^1(P^1, Λ)` from `H^1(A^1, Λ)` (O8b, file 3)
* `S4.Def_RP_EtCompact_CurveAll`: S4-EtCompact, D2 (O7, curve part): `H^(n+3) = 0` on `A¹`, `G_m` for every sheaf; `H^(n+4)(P¹, -) = 0`
* `S4.Def_RP_EtCompact_ExtInj`: S4-EtCompact, E1a (O7b): extending sections of point-supported sheaves along injective étale arrows
* `S4.Def_RP_EtCompact_StkTr`: S4-EtCompact, E2 (O7b): stalks along an open immersion
* `S4.Def_RP_EtCompact_GalTr`: S4-EtCompact (b3a): Galois actions on stalks along etale maps and isomorphisms of geometric points
* `S4.Def_RP_EtCompact_RelFull`: S4-EtCompact (b2) C4d-1/2: sections with prescribed generic germs over one etale `V` (relative fullness)
-/

set_option autoImplicit false

-- ===== S4.Def_RP_EtSheaves_HomConst =====
section

/-!
# S4-EtSheaves, part 8: the internal Hom out of a constant sheaf

`Hom(M_X, G) ≅ Hom_Λ(M, G(-))` (`homConstIso`): over `V`, a map `M_V → G|_V` is the same as a map
from the constant presheaf (the sheafification unit restricts to a `J.W`-map on `V`, because
`etComp` is cocontinuous), and a map out of a constant presheaf on `Over V` is its value at the
terminal object `V`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory Limits Opposite MonoidalCategory

noncomputable section

namespace RamanujanPetersson.EtSheaves

universe u

variable {X : Scheme.{u}} {Λ : Type u} [CommRing Λ]

variable (M : ModuleCat.{u} Λ) (G : EtSh Λ X)

/-- The sheafification unit, restricted to `Over V`. -/
def constUnitOver (V : X.Etale) :
    (Functor.const (Over V)ᵒᵖ).obj M ⟶ (Over.forget V).op ⋙ (constSh Λ X M).obj :=
  Functor.whiskerLeft (Over.forget V).op (toSheafify X.smallEtaleTopology (constPre M))

end RamanujanPetersson.EtSheaves

end

end

-- ===== S4.Def_RP_EtCompact_Coh =====
section

/-!
# S4-EtCompact, part 3: etale cohomology as `Ext` from the constant sheaf

`H Λ F n := Ext^n(Λ_X, F)` in `EtSh Λ X` (a Grothendieck abelian category, so `Ext` exists and
there are enough injectives). Long exact sequences in `F` are Mathlib's
`Ext.covariant_sequence_exact₁/₂/₃` (E0Probe amendment A7).

Comparisons (via `extAdjEquiv`):
* `closedH`: for a closed immersion `i : Z ⟶ X`, `H^n(X, i_* G) ≃ H^n(Z, G)`;
* `openH`: for an open immersion `j : U ⟶ X`, `Ext^n_X(j_! Λ_U, F) ≃ H^n(U, F|_U)`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Abelian

noncomputable section

namespace RamanujanPetersson.EtCompact

open RamanujanPetersson.EtSheaves

universe w v u

section ExtIso

end ExtIso

variable (Λ : Type u) [CommRing Λ]

/-- Functoriality of `H^n(X, -)`. -/
def Hmap {X : Scheme.{u}} {F G : EtSh Λ X} (φ : F ⟶ G) (n : ℕ) : H Λ F n →+ H Λ G n where
  toFun x := x.comp (Ext.mk₀ φ) (add_zero n)
  map_zero' := by simp
  map_add' x y := by simp [Ext.add_comp]

section Closed

end Closed

section Open

end Open

end RamanujanPetersson.EtCompact

end

end

-- ===== S4.Def_RP_EtCompact_P1 =====
section

/-!
# S4-EtCompact, part 11: the projective line `P^1_K = Proj K[X₀, X₁]` (O6, explicit compactifications)

`P1 K := Proj (homogeneousSubmodule (Fin 2) K)` with the standard grading of `MvPolynomial (Fin 2) K`.
The degree-0 part is `K` (`bij0`), the structure map `P1 K ⟶ Spec K` is proper (`P1.toSpecK`), and the
standard chart `D₊(X₀) = Spec (K[X₀, X₁]_(X₀)) ⟶ P1 K` is an open immersion (`P1.chart0`).
-/

set_option autoImplicit false

open AlgebraicGeometry MvPolynomial CategoryTheory

attribute [local instance] MvPolynomial.gradedAlgebra

noncomputable section

namespace RamanujanPetersson.EtCompact

universe u

variable (K : Type u) [Field K]

/-- The projective line `Proj K[X₀, X₁]`. -/
abbrev P1 : Scheme.{u} := Proj (homogeneousSubmodule (Fin 2) K)

instance P1.scalarTower0 :
    IsScalarTower K (homogeneousSubmodule (Fin 2) K 0) (MvPolynomial (Fin 2) K) :=
  IsScalarTower.of_algebraMap_eq (R := K) (S := ↥(homogeneousSubmodule (Fin 2) K 0))
    (A := MvPolynomial (Fin 2) K) (fun _ => rfl)

/-- The degree-0 part of `K[X₀, X₁]` is `K`. -/
theorem P1.bij0 : Function.Bijective (algebraMap K (homogeneousSubmodule (Fin 2) K 0)) := by
  constructor
  · intro a b h
    have h' := congrArg Subtype.val h
    exact (algebraMap K (MvPolynomial (Fin 2) K)).injective h'
  · rintro ⟨y, hy⟩
    rw [homogeneousSubmodule_zero, Submodule.mem_one] at hy
    obtain ⟨r, rfl⟩ := hy
    exact ⟨r, rfl⟩

theorem P1.X_mem (i : Fin 2) : (X i : MvPolynomial (Fin 2) K) ∈ homogeneousSubmodule (Fin 2) K 1 :=
  isHomogeneous_X K i

end RamanujanPetersson.EtCompact

end

end

-- ===== S4.Def_RP_EtSheaves_CutSet =====
section

/-!
# S4-EtSheaves, part 21: `F_S` for a subset `S`

For an open `W`: `openCut W F = j_! j^* F` with `openCutι : F_W ⟶ F`. For the closed complement of an open `V`:
`quotCut V F = coker (F_V ⟶ F)` (`= i_* i^* F`, part 19). For any `S`: `cut S F = (F_{closure S})_O` with
`O = interior (coborder S)` (`= coborder S`, open, when `S` is locally closed). For `S` locally closed the stalk of
`cut S F` is `F_s` over `S` (`cutStalkIso`) and zero elsewhere (`isZero_stalk_cut`).
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory Limits Topology

noncomputable section

namespace RamanujanPetersson.EtSheaves

universe u

variable (Λ : Type u) [CommRing Λ] {X : Scheme.{u}}

/-- The open `interior (coborder S)` (`= coborder S` for locally closed `S`). -/
def cutOpen (S : Set X) : X.Opens := ⟨interior (coborder S), isOpen_interior⟩

/-- The open `(closure S)ᶜ`. -/
def cutCompl (S : Set X) : X.Opens := ⟨(closure S)ᶜ, isClosed_closure.isOpen_compl⟩

end RamanujanPetersson.EtSheaves

end

end

-- ===== S4.Def_RP_EtCompact_Pres =====
section

/-!
# S4-EtCompact, part 8: presentations and the set-indexed `H^*_c`

`cutWV W V F` only depends on the locally closed set `W ∩ Vᶜ` (up to a canonical chain of stalkwise
isomorphisms). So `HcSet S F n := H^n(X, cut S F)` (`cut` from `Def_RP_EtSheaves_CutSet`, which is
`cutWV (cutOpen S) (cutCompl S)`) is computed by any presentation `S = W ∩ Vᶜ`, and the excision
long exact sequence holds for every locally closed `S` and open `O`:
`… → H^n_c(S ∩ O) → H^n_c(S) → H^n_c(S \ O) → H^(n+1)_c(S ∩ O) → …` (E0Probe P2 in subset form).
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Abelian TopologicalSpace

noncomputable section

namespace RamanujanPetersson.EtCompact

open RamanujanPetersson.EtSheaves

universe u

variable {Λ : Type u} [CommRing Λ] {X : Scheme.{u}}

theorem isIso_of_zero_zero {C : Type*} [Category C] {A B : C} (f : A ⟶ B) (hA : IsZero A)
    (hB : IsZero B) : IsIso f :=
  ⟨⟨hB.to_ A, hA.eq_of_src _ _, hB.eq_of_src _ _⟩⟩

section Pres

end Pres

section HcSet

end HcSet

section SetExc

end SetExc

end RamanujanPetersson.EtCompact

end

end

-- ===== S4.Def_RP_EtCompact_Cpt =====
section

/-!
# S4-EtCompact, part 9: compactifications, `R^n f_!` and `H^n_c` (O6, first part)

A compactification `c : Cpt f` of `f : X ⟶ B` is an open immersion `j : X ⟶ Z`, a closed immersion
`i : Z ⟶ P` and a proper `fbar : P ⟶ B` with `j ≫ i ≫ fbar = f`. Then
* `c.ext = j_! ⋙ i_*` (exact), `R^n f_! := R^n fbar_* ∘ c.ext` (`Functor.rightDerived`);
* `H^n_c(S, F) := H^n(P, c.ext (cut S F))` for `S ⊆ X` locally closed (`c.Hc`), with the excision
  long exact sequence (`excE_exact₁/₂/₃` for any exact `E`, here `E = c.ext`);
* independence of the compactification along a closed change of ambient `ι : P ⟶ P'`
  (`Cpt.pushAlong`, `Cpt.hcPushAlong`).
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Abelian TopologicalSpace

noncomputable section

namespace RamanujanPetersson.EtCompact

open RamanujanPetersson.EtSheaves

universe u

variable {Λ : Type u} [CommRing Λ]

section ExcE

end ExcE

/-- A **compactification** of `f : X ⟶ B`: `X` open in `Z` (via `j`), `Z` closed in `P` (via `i`),
`P` proper over `B`, compatibly with `f`. -/
structure Cpt {X B : Scheme.{u}} (f : X ⟶ B) where
  /-- the ambient proper `B`-scheme -/
  P : Scheme.{u}
  /-- the closure of `X` (any closed subscheme of `P` containing `X` as an open) -/
  Z : Scheme.{u}
  /-- the open immersion `X ⟶ Z` -/
  j : X ⟶ Z
  /-- the closed immersion `Z ⟶ P` -/
  i : Z ⟶ P
  /-- the proper structure map -/
  fbar : P ⟶ B
  isOpenImmersion_j : IsOpenImmersion j
  isClosedImmersion_i : IsClosedImmersion i
  isProper_fbar : IsProper fbar
  comm : j ≫ i ≫ fbar = f

attribute [instance] Cpt.isOpenImmersion_j Cpt.isClosedImmersion_i Cpt.isProper_fbar

namespace Cpt

end Cpt

end RamanujanPetersson.EtCompact

end

end

-- ===== S4.Def_RP_EtCompact_A1 =====
section

/-!
# S4-EtCompact, part 12: the affine line inside `P^1` (O6, explicit compactifications)

Mathlib has no dehomogenization, so we build `K[X₀, X₁]_(X₀) ≃+* K[t]` by hand: `dehom` (`X₀ ↦ 1`,
`X₁ ↦ t`) is injective on each homogeneous component (`eq_zero_of_dehom`), so the induced map
`awayDehom : Away 𝒜 X₀ →+* K[t]` is bijective (`awayEquivPoly`). Hence `chartA1 : A^1_K ⟶ P^1_K` is an open
immersion over `K` (`chartA1_toSpecK`), and `A1.cpt K : Cpt (A1.toSpecK K)` is the compactification
`A^1 ⊆ P^1 → Spec K` (closure `Z = P^1`).
-/

set_option autoImplicit false

open AlgebraicGeometry MvPolynomial CategoryTheory HomogeneousLocalization

attribute [local instance] MvPolynomial.gradedAlgebra

noncomputable section

namespace RamanujanPetersson.EtCompact

universe u

variable {K : Type u} [Field K]

/-- Dehomogenization `X₀ ↦ 1`, `X₁ ↦ t`. -/
abbrev dehom : MvPolynomial (Fin 2) K →ₐ[K] Polynomial K := aeval ![1, Polynomial.X]

theorem dehom_eq_sum (a : MvPolynomial (Fin 2) K) :
    dehom a = ∑ d ∈ a.support, Polynomial.C (coeff d a) * Polynomial.X ^ (d 1) := by
  rw [aeval_def, eval₂_eq']
  refine Finset.sum_congr rfl (fun d _ => ?_)
  simp [Fin.prod_univ_two]

theorem degree_two_of_mem_support {n : ℕ} {a : MvPolynomial (Fin 2) K} (ha : a.IsHomogeneous n)
    {d : Fin 2 →₀ ℕ} (hd : d ∈ a.support) : d 0 + d 1 = n := by
  have h := ha (mem_support_iff.1 hd)
  simpa [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_two] using h

/-- The coefficient of `t^(m 1)` in the dehomogenization of a homogeneous `a`. -/
theorem coeff_dehom {n : ℕ} {a : MvPolynomial (Fin 2) K} (ha : a.IsHomogeneous n)
    {m : Fin 2 →₀ ℕ} (hm : m 0 + m 1 = n) : (dehom a).coeff (m 1) = coeff m a := by
  rw [dehom_eq_sum, Polynomial.finsetSum_coeff]
  rw [Finset.sum_eq_single m]
  · rw [Polynomial.coeff_C_mul_X_pow, if_pos rfl]
  · intro d hd hdm
    rw [Polynomial.coeff_C_mul_X_pow, if_neg]
    intro h1
    apply hdm
    have hd' := degree_two_of_mem_support ha hd
    ext i
    fin_cases i
    · show d 0 = m 0
      omega
    · exact h1.symm
  · intro hm'
    rw [Polynomial.coeff_C_mul_X_pow, if_pos rfl]
    exact notMem_support_iff.1 hm'

/-- **Dehomogenization is injective on homogeneous polynomials.** -/
theorem eq_zero_of_dehom {n : ℕ} {a : MvPolynomial (Fin 2) K} (ha : a.IsHomogeneous n)
    (h0 : dehom a = 0) : a = 0 := by
  ext m
  rw [coeff_zero]
  by_cases hm : m ∈ a.support
  · rw [← coeff_dehom ha (degree_two_of_mem_support ha hm), h0, Polynomial.coeff_zero]
  · exact notMem_support_iff.1 hm

theorem dehom_X0 : dehom (X 0 : MvPolynomial (Fin 2) K) = 1 := by
  simp [dehom]

theorem dehom_X1 : dehom (X 1 : MvPolynomial (Fin 2) K) = Polynomial.X := by
  simp [dehom]

theorem isUnit_dehom_X0 :
    IsUnit (((dehom : MvPolynomial (Fin 2) K →ₐ[K] Polynomial K) : MvPolynomial (Fin 2) K →+* Polynomial K)
      (X 0)) := by
  rw [AlgHom.coe_toRingHom, dehom_X0]
  exact isUnit_one

/-- `K[X₀, X₁]_(X₀) → K[t]`, induced by `dehom`. -/
def awayDehom : Away (homogeneousSubmodule (Fin 2) K) (X 0 : MvPolynomial (Fin 2) K) →+* Polynomial K :=
  (Localization.awayLift ((dehom : MvPolynomial (Fin 2) K →ₐ[K] Polynomial K) :
      MvPolynomial (Fin 2) K →+* Polynomial K) (X 0) isUnit_dehom_X0).comp
    (algebraMap (Away (homogeneousSubmodule (Fin 2) K) (X 0 : MvPolynomial (Fin 2) K))
      (Localization.Away (X 0 : MvPolynomial (Fin 2) K)))

variable (K) in
/-- The affine line `A^1_K = Spec K[t]`. -/
abbrev A1 : Scheme.{u} := Spec (CommRingCat.of (Polynomial K))

variable (K) in
/-- The structure map `A^1_K ⟶ Spec K`. -/
def A1.toSpecK : A1 K ⟶ Spec (CommRingCat.of K) :=
  Spec.map (CommRingCat.ofHom (Polynomial.C : K →+* Polynomial K))

end RamanujanPetersson.EtCompact

end

end

-- ===== S4.Def_RP_EtCompact_P1Pts =====
section

/-!
# S4-EtCompact, part 27: points of `P^1_K` (O8a, file 1)

* `P1.genPt K`: the generic point `(0)`; `closure {genPt} = univ`, so `P^1_K` is irreducible (hence connected).
* `P1.infPt K`: the point `∞ = (X₀)`; every point whose ideal contains `X₀` is `∞` (`P1.eq_infPt_of_X0_mem`).
* The image of the chart `chartA1 : A^1_K ⟶ P^1_K` is `D₊(X₀)`, its complement is `{∞}`, so `{∞}` is closed and
  `Spec κ(∞) ⟶ P^1_K` is a closed immersion; for algebraically closed `K`, `κ(∞) ≅ K` is algebraically closed.
-/

set_option autoImplicit false

open AlgebraicGeometry MvPolynomial CategoryTheory

attribute [local instance] MvPolynomial.gradedAlgebra

noncomputable section

namespace RamanujanPetersson.EtCompact

universe u

variable (K : Type u) [Field K]

theorem P1.X_ne_zero (i : Fin 2) : (X i : MvPolynomial (Fin 2) K) ≠ 0 :=
  (MvPolynomial.X_prime (σ := Fin 2) (R := K) (i := i)).ne_zero

/-! ### The generic point -/

/-! ### The point at infinity -/

/-- A homogeneous polynomial of degree `d` is `c X₁^d` modulo `X₀`. -/
theorem P1.sub_monomial_mem_span_X0 {d : ℕ} {f : MvPolynomial (Fin 2) K} (hf : f.IsHomogeneous d) :
    f - monomial (Finsupp.single 1 d) (coeff (Finsupp.single 1 d) f) ∈
      Ideal.span ({X 0} : Set (MvPolynomial (Fin 2) K)) := by
  have hs : ({X 0} : Set (MvPolynomial (Fin 2) K)) = X '' {0} := Set.image_singleton.symm
  rw [hs, mem_ideal_span_X_image]
  intro m hm
  refine ⟨0, rfl, fun h0 => ?_⟩
  rw [mem_support_iff, coeff_sub, coeff_monomial] at hm
  by_cases hmd : Finsupp.single 1 d = m
  · rw [if_pos hmd, hmd, sub_self] at hm
    exact hm rfl
  · rw [if_neg hmd, sub_zero] at hm
    apply hmd
    have hdeg : m.degree = d := by
      by_contra h
      exact hm (hf.coeff_eq_zero h)
    rw [Finsupp.degree_eq_sum, Fin.sum_univ_two, h0, zero_add] at hdeg
    ext j
    fin_cases j
    · simp [h0]
    · simp [hdeg]

/-- Every homogeneous polynomial of positive degree lies in `(X₀, X₁)`. -/
theorem P1.mem_span_X_of_pos {d : ℕ} (hd : 0 < d) {f : MvPolynomial (Fin 2) K} (hf : f.IsHomogeneous d) :
    f ∈ Ideal.span (X '' (Set.univ : Set (Fin 2)) : Set (MvPolynomial (Fin 2) K)) := by
  rw [mem_ideal_span_X_image]
  intro m hm
  by_contra hne
  simp only [not_exists, not_and, not_not] at hne
  have hm0 : m = 0 := Finsupp.ext fun j => hne j (Set.mem_univ j)
  have hdeg : m.degree = d := by
    by_contra h
    exact (mem_support_iff.mp hm) (hf.coeff_eq_zero h)
  rw [hm0, Finsupp.degree_eq_sum, Fin.sum_univ_two] at hdeg
  simp only [Finsupp.coe_zero, Pi.zero_apply, add_zero] at hdeg
  omega

/-! ### The chart `A^1_K ⊆ P^1_K` and its complement `{∞}` -/

end RamanujanPetersson.EtCompact

end

end

-- ===== S4.Def_RP_EtCompact_Spread =====
section

/-!
# S4-EtCompact, O9b part 6a: an extension of `Λ_X` by a lisse sheaf is lisse

* `constantSheaf_additive'`, `IsLisse.biprod'`: lisse ⊞ lisse is lisse;
* `exists_local_lift`: near every point, `1 ∈ Λ_X` lifts along an epimorphism `g : P ⟶ Λ_X`;
* `exists_section`: such a local lift gives a section `Λ_V → P|_V` of `g|_V`;
* **`isLisse_of_ext`**: in a short exact `0 → G → P → Λ_X → 0` with `G` lisse, `P` is lisse
  (locally `P|_V ≅ G|_V ⊞ Λ_V ≅ (M ⊞ Λ)_V`).
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

namespace RamanujanPetersson.EtCompact

open RamanujanPetersson.EtSheaves

universe u

variable {X : Scheme.{u}} {Λ : Type u} [CommRing Λ]

/-- Constant sheaves preserve binary biproducts (a left adjoint preserves binary coproducts). -/
instance constantSheaf_preservesBinaryBiproducts' :
    PreservesBinaryBiproducts (constantSheaf X.smallEtaleTopology (ModuleCat.{u} Λ)) := by
  have := (constantSheafAdj X.smallEtaleTopology (ModuleCat.{u} Λ) (terminalIsTerminal (C := X.Etale))).isLeftAdjoint
  have : PreservesColimitsOfSize.{0, 0} (constantSheaf X.smallEtaleTopology (ModuleCat.{u} Λ)) :=
    (constantSheafAdj X.smallEtaleTopology (ModuleCat.{u} Λ)
      (terminalIsTerminal (C := X.Etale))).leftAdjoint_preservesColimits
  exact preservesBinaryBiproducts_of_preservesBinaryCoproducts _

/-- Restricting a local lift of `1` keeps it a local lift of `1`. -/
theorem lift_restrict {P : EtSh Λ X} (g : P ⟶ unitSh Λ X) {V W : X.Etale} (a : V ⟶ W)
    {s : P.obj.obj (op W)} (hs : (g.hom.app (op W)).hom s = (constUnit (ModuleCat.of Λ Λ) W).hom 1) :
    (g.hom.app (op V)).hom ((P.obj.map a.op).hom s) = (constUnit (ModuleCat.of Λ Λ) V).hom 1 := by
  have h1 := congrArg (fun φ => φ.hom s) (g.hom.naturality a.op)
  have h2 := (toSheafify X.smallEtaleTopology (constPre (X := X) (ModuleCat.of Λ Λ))).naturality a.op
  change 𝟙 _ ≫ constUnit (ModuleCat.of Λ Λ) V = constUnit (ModuleCat.of Λ Λ) W ≫ (unitSh Λ X).obj.map a.op at h2
  rw [Category.id_comp] at h2
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at h1
  rw [h1, hs, h2, ModuleCat.hom_comp, LinearMap.comp_apply]

end RamanujanPetersson.EtCompact

end

end

-- ===== S4.Def_RP_EtCompact_P1Cover =====
section

/-!
# S4-EtCompact, part 33: the second chart of `P^1` and `H^1(P^1, Λ)` from `H^1(A^1, Λ)` (O8b, file 3)

* `dehom' = dehom ∘ swap` (`X₁ ↦ 1`, `X₀ ↦ t`), `awayDehom' : K[X₀, X₁]_(X₁) ≃ K[t]`, the chart
  `chartA1' : A^1_K ⟶ P^1_K` (`t ↦ [t : 1]`) with range `D₊(X₁)`.
* `P1.cover`: the two charts cover `P^1`; their overlap is nonempty and connected (`P^1` irreducible).
* **`P1.subsingleton_h1`**: `H^1(A^1, Λ) = 0 ⇒ H^1(P^1, Λ) = 0` (`subsingleton_h1_of_cover`).
-/

set_option autoImplicit false

open AlgebraicGeometry MvPolynomial CategoryTheory HomogeneousLocalization

attribute [local instance] MvPolynomial.gradedAlgebra

noncomputable section

namespace RamanujanPetersson.EtCompact

open RamanujanPetersson.EtSheaves

universe u

section Chart1

variable {K : Type u} [Field K]

/-- The swap `X₀ ↔ X₁`. -/
abbrev swapP : MvPolynomial (Fin 2) K →ₐ[K] MvPolynomial (Fin 2) K := rename (Equiv.swap (0 : Fin 2) 1)

end Chart1

section Cover

end Cover

end RamanujanPetersson.EtCompact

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

section Curves

variable (k : Type) [Field k] [IsAlgClosed k] {Λ : Type} [CommRing Λ] (l : ℕ) [Fact l.Prime] (hl : (l : k) ≠ 0)
  (m : ℕ) (hΛ : ((l ^ m : ℕ) : Λ) = 0)

include hl hΛ

/-- **`H^(n+3)(A¹, F) = 0`** for every sheaf `F`. -/
theorem A1.H_add_three_eq_zero_all (F : EtSh Λ (A1 k)) (n : ℕ) (e : H Λ F (n + 3)) : e = 0 :=
  affine_H_add_three_eq_zero_all k[X] (fun y hy => gal_closed k k[X] y hy)
    (fun M e => H_genPt_eq_zero k l hl m hΛ 0 M e) (A1.isZero_R1_qt k l hl m hΛ) F n e

end Curves

end RamanujanPetersson.EtCompact.CurveHn

end

end

-- ===== S4.Def_RP_EtCompact_ExtInj =====
section

/-!
# S4-EtCompact, E1a (O7b): extending sections of point-supported sheaves along injective étale arrows

Hypotheses as in `Cech.exists_delta`: `Y` locally noetherian, the stalks of `F` vanish at non-closed points (`hF`),
`Gal y` is trivial at closed points (`hG`).

* **`ext_of_inj`**: for `h : W ⟶ T` with `h.left` injective and `W` affine, every section of `F` over `W` is the
  restriction of a section over `T`;
* `opnLE`, `opnLE_comp`: inclusions of open étale sub-objects; **`exists_factor`**: arrows into `opn T U` and `opn T V`
  agreeing over `T` factor through `opn T (U ⊓ V)`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open CategoryTheory Limits AlgebraicGeometry Opposite TopologicalSpace
open RamanujanPetersson.EtSheaves

noncomputable section

namespace RamanujanPetersson.EtCompact.Cech

universe u

variable {Λ : Type u} [CommRing Λ] {Y : Scheme.{u}} (F : EtSh Λ Y)

section Opn

variable {X : Scheme.{u}}

/-- The inclusion `opn T U' ⟶ opn T U` for `U' ≤ U`. -/
def opnLE (T : X.Etale) {U' U : T.left.Opens} (hle : U' ≤ U) : opn T U' ⟶ opn T U :=
  MorphismProperty.Over.homMk (T.left.homOfLE hle) (by
    change T.left.homOfLE hle ≫ U.ι ≫ T.hom = U'.ι ≫ T.hom
    rw [← Category.assoc, Scheme.homOfLE_ι])

theorem opnLE_left (T : X.Etale) {U' U : T.left.Opens} (hle : U' ≤ U) :
    (opnLE T hle).left = T.left.homOfLE hle := rfl

theorem opnLE_comp (T : X.Etale) {U' U : T.left.Opens} (hle : U' ≤ U) : opnLE T hle ≫ opnι T U = opnι T U' :=
  MorphismProperty.Over.Hom.ext (Scheme.homOfLE_ι _ hle)

theorem opnι_cancel (T : X.Etale) (U : T.left.Opens) {Z : X.Etale} (u v : Z ⟶ opn T U)
    (h : u ≫ opnι T U = v ≫ opnι T U) : u = v := by
  have h' : u.left ≫ U.ι = v.left ≫ U.ι := congrArg (fun f => f.left) h
  exact MorphismProperty.Over.Hom.ext ((cancel_mono U.ι).1 h')

end Opn

end RamanujanPetersson.EtCompact.Cech

end

end

-- ===== S4.Def_RP_EtCompact_StkTr =====
section

/-!
# S4-EtCompact, E2 (O7b): stalks along an open immersion

For an open immersion `j : U ⟶ X` and a point `t : U`:
* `mapPtIso j t`: the geometric points `geomPtAt t ≫ j` and `geomPtAt (j t)` are isomorphic;
* **`resStkIso`**: `(j^* F)_t ≅ F_(j t)`; **`lshStkIso`**: `(j_! G)_(j t) ≅ G_t` (naturally);
* `isZero_res`, `isZero_lsh_kernel`, `isZero_lsh_cokernel`: vanishing transfers along these isomorphisms;
* `isZero_cokernel_counit`: the cokernel of `j_! j^* F ⟶ F` vanishes at `j t`;
* **`pushStkIso`**: `((g ≫ j)_* M)_(j t) ≅ (g_* M)_t`, naturally in `M`; `epi_map_of_iso`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

namespace RamanujanPetersson.EtCompact.StkTr

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact

universe u

variable {U X : Scheme.{u}} (j : U ⟶ X) [IsOpenImmersion j]

theorem pt_map (t : U) : ((geomPtAt t).map j).pt =
    Spec.map (j.residueFieldMap t ≫ CommRingCat.ofHom (algebraMap (U.residueField t)
      (SeparableClosure (U.residueField t)))) ≫ X.fromSpecResidueField (j t) := by
  change (Spec.map (CommRingCat.ofHom (algebraMap (U.residueField t) (SeparableClosure (U.residueField t)))) ≫
    U.fromSpecResidueField t) ≫ j = _
  rw [Category.assoc, ← Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField, ← Category.assoc]
  exact congrArg (· ≫ X.fromSpecResidueField (j t)) (Spec.map_comp _ _).symm

theorem sep_map (t : U) : @Algebra.IsSeparable (X.residueField (j t)) (SeparableClosure (U.residueField t)) _ _
    (j.residueFieldMap t ≫ CommRingCat.ofHom (algebraMap (U.residueField t)
      (SeparableClosure (U.residueField t)))).hom.toAlgebra := by
  let _ : Algebra (X.residueField (j t)) (SeparableClosure (U.residueField t)) :=
    (j.residueFieldMap t ≫ CommRingCat.ofHom (algebraMap (U.residueField t)
      (SeparableClosure (U.residueField t)))).hom.toAlgebra
  refine Algebra.IsSeparable.of_equiv_equiv (A₁ := U.residueField t) (B₁ := SeparableClosure (U.residueField t))
    (asIso (j.residueFieldMap t)).symm.commRingCatIsoToRingEquiv (RingEquiv.refl _) ?_
  refine RingHom.ext fun r => ?_
  have e : (j.residueFieldMap t).hom ((inv (j.residueFieldMap t)).hom r) = r :=
    congrArg (fun f => f.hom r) (IsIso.inv_hom_id (j.residueFieldMap t))
  exact congrArg (algebraMap (U.residueField t) (SeparableClosure (U.residueField t))) e

end RamanujanPetersson.EtCompact.StkTr

end

end

-- ===== S4.Def_RP_EtCompact_GalTr =====
section

/-!
# S4-EtCompact (b3a): Galois actions on stalks along etale maps and isomorphisms of geometric points

* `resFib_stalkAut`: the germ isomorphism `resFib g t : (res g F)_t ≅ F_(t ≫ g)` intertwines the action of an
  automorphism `τ` of `Spec Ω` over `U` on both sides;
* `autHom_ptIso`: across an isomorphism `e` of geometric points, `τ` on the target corresponds to
  `e.hom.left ≫ τ ≫ e.inv.left` on the source (`ptIso e`), and `stalkAut_ptIso` on stalks;
* for an open immersion `g` and `y : U`: `sepO g y : Ω_(g y) ≃ Ω_y` (behind `StkTr.mapPtIso`), the Galois transport
  `galTr g y : Gal (g y) → Gal y` (`galTrHom`, `galTr_left`), `resTrIso g y Λ F : (g^* F)_y ≅ F_(g y)` and
  **`stalkAut_resTr`**: `resTrIso` carries `galRep (g^* F) y (galTr σ)` to `galRep F (g y) σ`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

namespace RamanujanPetersson.EtCompact.GalTr

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact

universe u

section Res

variable {U X : Scheme.{u}} (g : U ⟶ X) [Etale g] (t : GeomPt U)

omit [Etale g] in
theorem map_aut {τ : Spec (CommRingCat.of t.Ω) ⟶ Spec (CommRingCat.of t.Ω)} (hτ : τ ≫ t.pt = t.pt) :
    τ ≫ (t.map g).pt = (t.map g).pt :=
  (Category.assoc _ _ _).symm.trans (congrArg (· ≫ g) hτ)

variable (Λ : Type u) [CommRing Λ]

/-- Germs under `stalkAut`. -/
theorem germ_stalkAut {Y : Scheme.{u}} (s : GeomPt Y) {τ : Spec (CommRingCat.of s.Ω) ⟶ Spec (CommRingCat.of s.Ω)}
    (hτ : τ ≫ s.pt = s.pt) (F : EtSh Λ Y) (W : Y.Etale) (a : s.point.fiber.obj W) :
    s.point.toPresheafFiber W a F.obj ≫ (s.stalkAut Λ τ hτ).app F =
      s.point.toPresheafFiber W ((s.autHom τ hτ).hom.app W a) F.obj :=
  ModuleCat.hom_ext (LinearMap.ext fun z => GeomPt.stalkAut_toPresheafFiber (s := s) (Λ := Λ) τ hτ F W a z)

end Res

section Pt

variable {X : Scheme.{u}}

/-- **Conjugation across an isomorphism of geometric points.** -/
theorem autHom_ptIso {s t : GeomPt X} (e : CategoryTheory.Over.mk s.pt ≅ CategoryTheory.Over.mk t.pt)
    (τ : Spec (CommRingCat.of t.Ω) ⟶ Spec (CommRingCat.of t.Ω)) (hτ : τ ≫ t.pt = t.pt)
    (hτs : (e.hom.left ≫ τ ≫ e.inv.left) ≫ s.pt = s.pt) :
    s.autHom (e.hom.left ≫ τ ≫ e.inv.left) hτs ≫ (GPtIso.ptIso e).hom = (GPtIso.ptIso e).hom ≫ t.autHom τ hτ := by
  have h : (Over.homMk (e.hom.left ≫ τ ≫ e.inv.left) hτs :
      CategoryTheory.Over.mk s.pt ⟶ CategoryTheory.Over.mk s.pt) ≫ e.hom =
        e.hom ≫ (Over.homMk τ hτ : CategoryTheory.Over.mk t.pt ⟶ CategoryTheory.Over.mk t.pt) := by
    apply CategoryTheory.Over.OverMorphism.ext
    change (e.hom.left ≫ τ ≫ e.inv.left) ≫ e.hom.left = e.hom.left ≫ τ
    rw [Category.assoc, Category.assoc, ← Over.comp_left, e.inv_hom_id, Over.id_left]
    exact congrArg (e.hom.left ≫ ·) (Category.comp_id τ)
  apply GrothendieckTopology.Point.hom_ext
  ext U a
  have h' : ∀ a' : CategoryTheory.Over.mk t.pt ⟶ (Scheme.Etale.forget X).obj U,
      (Over.homMk (e.hom.left ≫ τ ≫ e.inv.left) hτs :
        CategoryTheory.Over.mk s.pt ⟶ CategoryTheory.Over.mk s.pt) ≫ e.hom ≫ a' =
      e.hom ≫ (Over.homMk τ hτ : CategoryTheory.Over.mk t.pt ⟶ CategoryTheory.Over.mk t.pt) ≫ a' := fun a' => by
    rw [← Category.assoc, h, Category.assoc]
  exact h' a

end Pt

section Open

variable {U X : Scheme.{u}} (g : U ⟶ X) [IsOpenImmersion g] (y : U)

variable (Λ : Type u) [CommRing Λ]

theorem stalkAut_congr {Y : Scheme.{u}} (s : GeomPt Y)
    {τ τ' : Spec (CommRingCat.of s.Ω) ⟶ Spec (CommRingCat.of s.Ω)}
    (hτ : τ ≫ s.pt = s.pt) (hτ' : τ' ≫ s.pt = s.pt) (h : τ = τ') : s.stalkAut Λ τ hτ = s.stalkAut Λ τ' hτ' := by
  subst h
  rfl

end Open

end RamanujanPetersson.EtCompact.GalTr

end

end

-- ===== S4.Def_RP_EtCompact_RelFull =====
section

/-!
# S4-EtCompact (b2) C4d-1/2: sections with prescribed generic germs over one etale `V` (relative fullness)

`x0 : X` lies in every nonempty open of `X`, `G` is a locally constant etale sheaf on `X` with charts at `x0`
(`FullAbs.HChart`), `V : X.Etale`. A function `μ` from the lifts of `x̄₀ = geomPtAt x0` to `V` into the stalk `G_x̄₀`
which is Galois-equivariant (`Equi`) is the germ function of a section of `G` over `V` (`exists_sec`). The proof is
the gluing argument of `FullAbs.exists_good`, with the local existence `LocalEx.exists_good` redone for `μ`.

* `orbFun b m`: the equivariant function extending `b ↦ m` along the Galois orbit of `b` (zero elsewhere), for `m`
  fixed by the stabilizer of `b` (`orbFun_equi`, `orbFun_val`).
* **`exists_sec_orb`**: under the same hypotheses, a section of `G` over `V` with germ `m` at `b`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

namespace RamanujanPetersson.EtCompact.RelFull

open RamanujanPetersson.EtSheaves

universe u

variable {Λ : Type u} [CommRing Λ] {X : Scheme.{u}} (x0 : X) (G : EtSh Λ X) {V : X.Etale}

/-- Galois equivariance of a function on the lifts of `geomPtAt x0` to `V`. -/
def Equi (μ : (geomPtAt x0).point.fiber.obj V → stalk Λ G x0) : Prop :=
  ∀ (σ : Gal x0) (a : (geomPtAt x0).point.fiber.obj V), μ ((galAct x0 σ).app V a) = galRep Λ G x0 σ (μ a)

/-- `y ∈ G(T)` is good over `g : T ⟶ V`: its germ at every lift `a` is `μ (g a)`. -/
def Good (μ : (geomPtAt x0).point.fiber.obj V → stalk Λ G x0) {T : X.Etale} (g : T ⟶ V)
    (y : G.obj.obj (op T)) : Prop :=
  ∀ a : (geomPtAt x0).point.fiber.obj T,
    ((geomPtAt x0).point.toPresheafFiber T a G.obj).hom y = μ ((geomPtAt x0).point.fiber.map g a)

end RamanujanPetersson.EtCompact.RelFull

end

end


