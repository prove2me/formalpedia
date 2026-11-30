-- Prove2me | Definitions.hex_29.hex_65.Def_RPLib_FX_EtPBCC3_012
-- name    : RPLib_FX_EtPBCC3_012
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-11-27T07:52:36.265952+00:00
-- url     : https://prove2.me/theorems/296578fb-1001-59f0-b8f8-d75bf71e4c3c
-- title:
--   Compactly supported étale cohomology of affine space with Tate twists, library file 012
-- statement:
--   File 012 of the library for compactly supported étale cohomology of affine space with Tate twists: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtCompact_P1Exc`: S4-EtCompact, part 28: excision on `P^1_K` at `∞` (O8a, file 2)
--   * `S4.Def_RP_EtPBC_B_Rsh`: S4-EtPBC-B, D1: stalks of `R^q f_!` are the compactly supported cohomology of the geometric fibre
--   * `S4.Def_RP_EtCompact_BC`: S4-EtCompact, part 13: base change and products of compactifications; `P^1`-bundles (O6)
--   * `S4.Def_RP_EtPBC_C2_Tow`: S4-EtPBC-C2, part 2: tower maps (iterated `P^1`-bundles up to isomorphism)
--   * `S4.Def_RP_EtLeray_Low`: S4-EtLeray, part 3: `R¹ N` as a cokernel, and the low-degree consequences
--   * `S4.Def_RP_EtPBC_B_RshA`: S4-EtPBC-B, D2: `P4` for the relative affine line and the coordinate projections of `A^n`
--   * `S4.Def_RP_EtPBC_C1_IsoG`: S4-EtPBC-C1, part 4: the generic base change morphism is an isomorphism when `β` is one and `Lc`
--   * `S4.Def_RP_EtPBC_C1_IsoB`: S4-EtPBC-C1, part 5: the base change morphism is an isomorphism along isomorphisms
--   * `S4.Def_RP_EtPBC_C2_HPullG`: S4-EtPBC-C2, part 5a: pull-back on `Ext` along an exact functor (generic)
--   * `S4.Def_RP_EtPBC_C2_FibBC`: S4-EtPBC-C2, part 6: fibre transport for base-changed compactifications (FIB-TR)
--   * `S4.Def_RP_EtPBC_C3_Tw`: S4-EtPBC-C3, part 1: the Tate twists `Λ(n)` (row TW; the single definition of the project)
--   * `S4.Def_RP_EtPBC_C3_LinA`: S4-EtPBC-C3, part 2: the Kummer step of the trace, `Λ`-linear
--   * `S4.Def_RP_EtLin_PBC`: S4-EtLin, PBC: S4-EtPBC-C1's proper base change isomorphisms, `Λ`-linearly
--   * `S4.Def_RP_EtLeray_HcL`: S4-EtLeray, part 13: one-row Leray for compact supports (P5)
--
--   **Formalization note.** One file of a library formalizing the étale cohomology with compact supports of affine space over an algebraically closed field $K$ with Tate-twisted coefficients: for $\Lambda$ a finite ring with $\ell^m \Lambda = 0$ ($\ell$ invertible in $K$) and $\Lambda(k)$ the constant sheaf $(\Lambda \otimes \mu_{\ell^m})^{\otimes k}$, $H^q_c(\mathbb{A}^{n+1}_K, \Lambda(k)) = 0$ for $q \ne 2n+2$ and $H^{2n+2}_c(\mathbb{A}^{n+1}_K, \Lambda(n+1)) \cong \Lambda$ $\Lambda$-linearly, via $R^q \mathrm{pr}_!$ of the relative affine line and induction on the dimension. It builds on the proper base change libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtPBCB_*`, `RPLib_FX_EtPBCC1_*`, `RPLib_FX_EtPBCC2_*`). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   SGA 4, Exposé XVII (P. Deligne, cohomologie à supports propres) and Exposé XVIII, 2.9 (P. Deligne, morphisme trace), Lecture Notes in Math. 305, Springer (1973); P. Deligne, SGA 4 1/2, [Arcata], Lecture Notes in Math. 569 (1977); J. S. Milne, Étale Cohomology, Princeton University Press (1980), Chapter VI

import Mathlib
import Definitions.hex_a7.hex_15.Def_RPLib_FX_EtPBCC1_011
import Definitions.hex_32.hex_b9.Def_RPLib_FX_EtPBCC3_004
import Definitions.hex_09.hex_ec.Def_RPLib_FX_EtPBCC3_009

/-!
# Compactly supported étale cohomology of affine space with Tate twists, library file 012

Declarations of the formalization of compactly supported étale cohomology of affine space over an
algebraically closed field with Tate-twisted coefficients: H^q_c(A^(n+1), Λ(k)) = 0 for q ≠ 2n+2 and
H^(2n+2)_c(A^(n+1), Λ(n+1)) ≃ Λ, Λ-linearly, re-hosted declaration by declaration from the library
modules below, on top of the proper base change libraries RPLib_FX_EtPBC, RPLib_FX_EtPBCB,
RPLib_FX_EtPBCC1 and RPLib_FX_EtPBCC2. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_EtCompact_P1Exc`: S4-EtCompact, part 28: excision on `P^1_K` at `∞` (O8a, file 2)
* `S4.Def_RP_EtPBC_B_Rsh`: S4-EtPBC-B, D1: stalks of `R^q f_!` are the compactly supported cohomology of the geometric fibre
* `S4.Def_RP_EtCompact_BC`: S4-EtCompact, part 13: base change and products of compactifications; `P^1`-bundles (O6)
* `S4.Def_RP_EtPBC_C2_Tow`: S4-EtPBC-C2, part 2: tower maps (iterated `P^1`-bundles up to isomorphism)
* `S4.Def_RP_EtLeray_Low`: S4-EtLeray, part 3: `R¹ N` as a cokernel, and the low-degree consequences
* `S4.Def_RP_EtPBC_B_RshA`: S4-EtPBC-B, D2: `P4` for the relative affine line and the coordinate projections of `A^n`
* `S4.Def_RP_EtPBC_C1_IsoG`: S4-EtPBC-C1, part 4: the generic base change morphism is an isomorphism when `β` is one and `Lc`
* `S4.Def_RP_EtPBC_C1_IsoB`: S4-EtPBC-C1, part 5: the base change morphism is an isomorphism along isomorphisms
* `S4.Def_RP_EtPBC_C2_HPullG`: S4-EtPBC-C2, part 5a: pull-back on `Ext` along an exact functor (generic)
* `S4.Def_RP_EtPBC_C2_FibBC`: S4-EtPBC-C2, part 6: fibre transport for base-changed compactifications (FIB-TR)
* `S4.Def_RP_EtPBC_C3_Tw`: S4-EtPBC-C3, part 1: the Tate twists `Λ(n)` (row TW; the single definition of the project)
* `S4.Def_RP_EtPBC_C3_LinA`: S4-EtPBC-C3, part 2: the Kummer step of the trace, `Λ`-linear
* `S4.Def_RP_EtLin_PBC`: S4-EtLin, PBC: S4-EtPBC-C1's proper base change isomorphisms, `Λ`-linearly
* `S4.Def_RP_EtLeray_HcL`: S4-EtLeray, part 13: one-row Leray for compact supports (P5)
-/

set_option autoImplicit false

-- ===== S4.Def_RP_EtCompact_P1Exc =====
section

/-!
# S4-EtCompact, part 28: excision on `P^1_K` at `∞` (O8a, file 2)

General facts:
* `Hmap_zero_injective`: `H^0(X, -)` sends monomorphisms to injections; so `extO` is injective in degree 0.
* `cutUnivIso : cut univ F ≅ F`; `cutRangeIso i F : cut (range i) F ≅ i_* i^* F` for a closed immersion `i`
  (from the EtSheaves cut sequence), hence `hcRangeEquiv : H^n_c(range i, F) ≃+ H^n(Z, i^* F)`.
* The point scheme `Spec κ(y)` of a point `y`: `Spec κ(y) ⟶ Spec κ(y)`'s residue map is an isomorphism and
  `κ(pt) ≅ κ(y)`; for `κ(y)` algebraically closed, `H^(n+1)(Spec κ(y), -) = 0` (`H_ptOf_eq_zero`), so
  `H^(n+1)_c({y}, F) = 0` for every closed point `y` with algebraically closed residue field (`hc_closedPt_eq_zero`).

On `P^1_K` (`K` algebraically closed), with `S = univ` and `O = A^1 = D₊(X₀)` (`S \ O = {∞}`), the excision sequence
gives: `extO : H^m_c(A^1 ⊆ P^1, F) → H^m(P^1, cut univ F)` is bijective for `m ≥ 2`, surjective for `m = 1` and
injective for `m = 0` (`P1.extO_bijective`, `P1.extO_one_surjective`, `extO_zero_injective`).
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Abelian TopologicalSpace

noncomputable section

namespace RamanujanPetersson.EtCompact

open RamanujanPetersson.EtSheaves

universe u

section General

variable {Λ : Type u} [CommRing Λ] {X : Scheme.{u}}

section Closed

variable {Z : Scheme.{u}} (i : Z ⟶ X) [IsClosedImmersion i]

/-- `H^n_c(range i, F) ≃+ H^n(Z, i^* F)` for a closed immersion `i`. -/
def hcRangeEquiv (F : EtSh Λ X) (n : ℕ) : HcSet Λ (Set.range i) F n ≃+ H Λ ((pull i Λ).obj F) n :=
  (Hiso Λ (cutRangeIso i F) n).trans (closedH Λ i _ n)

end Closed

end General

section Point

end Point

section P1

end P1

end RamanujanPetersson.EtCompact

end

end

-- ===== S4.Def_RP_EtPBC_B_Rsh =====
section

/-!
# S4-EtPBC-B, D1: stalks of `R^q f_!` are the compactly supported cohomology of the geometric fibre

For a compactification `c : Cpt f` (`X ⊆ Z ⊆ P`, `P` proper over `B`) and a geometric point `s` of `B`:
* `fibCpt c s`: the base change of `c` to `s`, a compactification of `X_s ⟶ Spec Ω`
  (`P_s = fib c.fbar s`, `Z_s = Z ×_P P_s`, `X_s = X ×_Z Z_s`);
* `extBC`: `ι_P^* (i_* j_! F) ≅ i_{s*} j_{s!} (ι_X^* F)` (`closedBC` + `lshPullBC`);
* **`rshriek_stalk`**: if `c.fbar` satisfies `PBCGood` at `s` (e.g. `(P^1)^{n+1}_S ⟶ S`, `good_towerP`), then
  `(R^q f_! F)_s ≃+ H^q_c(X_s, F|X_s)` (computed with `fibCpt c s`).
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits

noncomputable section

namespace RamanujanPetersson.EtPBC

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact

universe u

section Fib

variable {X B : Scheme.{u}} {f : X ⟶ B} (c : Cpt f) (s : GeomPt B)

variable (Λ : Type u) [CommRing Λ]

/-- **Stalks of `R^q f_!` at `s`** are `H^q_c` of the geometric fibre (given `PBCGood` for `c.fbar`). -/
theorem rshriek_stalk (hg : PBCGood Λ c.fbar s) (F : EtSh Λ X) (q : ℕ) :
    Nonempty (ToType ((s.stalkF Λ).obj ((c.Rshriek Λ q).obj F)) ≃+
      (fibCpt c s).Hc Λ Set.univ ((pull (cptιX c s) Λ).obj F) q) := by
  obtain ⟨e⟩ := pbc_of_good Λ c.fbar s hg ((c.ext Λ).obj F) q
  exact ⟨e.trans (Hiso Λ (extBC c s Λ F ≪≫
    ((fibCpt c s).ext Λ).mapIso (cutUnivIso (Λ := Λ) ((pull (cptιX c s) Λ).obj F)).symm) q)⟩

end Fib

end RamanujanPetersson.EtPBC

end

end

-- ===== S4.Def_RP_EtCompact_BC =====
section

/-!
# S4-EtCompact, part 13: base change and products of compactifications; `P^1`-bundles (O6)

* `Cpt.baseChange c g : Cpt (pullback.snd f g)`: a compactification `X ⊆ Z ⊆ P → B` of `f` gives
  `X ×_B B' ⊆ Z ×_B B' ⊆ P ×_B B' → B'` (open immersions, closed immersions and proper maps are stable under
  base change).
* `Cpt.prod c₁ c₂ : Cpt (pullback.snd f₁ f₂ ≫ f₂)`: `X₁ ×_B X₂ ⊆ Z₁ ×_B Z₂ ⊆ P₁ ×_B P₂ → B`.
* `A1.cptOver K g : Cpt (pullback.snd (A1.toSpecK K) g)`: the relative affine line `A^1_S ⊆ P^1_S → S` for any
  `g : S ⟶ Spec K` (the `P^1`-bundle compactification used for relative curves; `A^{m+1} → A^m` is the case
  `S = A^m`).
* `Cpt.closedExt c k`, `Cpt.RshriekCl`, `Cpt.HcCl`: for a closed immersion `k : Y ⟶ X`, `R(k ≫ f)_! := R f_! ∘ k_*`
  and `H^n_c(Y, G) := H^n_c(X, k_* G)` (closed subschemes of a compactified `X`, e.g. of `A^n`).
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits

noncomputable section

namespace RamanujanPetersson.EtCompact

open RamanujanPetersson.EtSheaves

universe u

variable {Λ : Type u} [CommRing Λ]

namespace Cpt

end Cpt

variable (K : Type u) [Field K]

/-- **The relative affine line `A^1_S ⊆ P^1_S → S`** for `g : S ⟶ Spec K`. -/
def A1.cptOver {S : Scheme.{u}} (g : S ⟶ Spec (CommRingCat.of K)) :
    Cpt (pullback.snd (A1.toSpecK K) g) :=
  (A1.cpt K).baseChange g

end RamanujanPetersson.EtCompact

end

end

-- ===== S4.Def_RP_EtPBC_C2_Tow =====
section

/-! # S4-EtPBC-C2, part 2: tower maps (iterated `P^1`-bundles up to isomorphism)

`IsTower K gS h` for `h : Y ⟶ S`: generated by `qV K gS : P^1_S ⟶ S`, `qV K (h ≫ gS) ≫ h` and precomposition
with isomorphisms. Tower maps are proper, have Noetherian source over a Noetherian `S`, are `PBCGood` at every
`K`-rational geometric point (`IsTower.good`), are stable under base change (`IsTower.baseChange`) and under
composition of towers (`IsTower.comp`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits

noncomputable section

namespace RamanujanPetersson.EtPBC.C2

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtPBC RamanujanPetersson.EtCompact
  RamanujanPetersson.EtPBC.Z3

section Def

end Def

section Good

end Good

section BC

end BC

section Shapes
variable (K : Type) [Field K]

/-- `A1.cpt K` is a tower Cpt. -/
theorem isTower_A1 : IsTower K (𝟙 (Spec (CommRingCat.of K))) (A1.cpt K).fbar := isTower_P1 K

end Shapes

end RamanujanPetersson.EtPBC.C2

end

end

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

theorem RdQ_g : RdQ P R ≫ (S01 P R).g = 0 := by
  change R.map (dQ P) ≫ R.map (P.cocomplex.d 1 2) = 0
  rw [← R.map_comp, dQ_d12, R.map_zero]

/-- `R(Qc P) ↪ R(P¹)` is a kernel of `R(P¹ → P²)`. -/
def RdQ_isKernel : IsLimit (KernelFork.ofι (RdQ P R) (RdQ_g P R)) :=
  KernelFork.mapIsLimit _ (shExact₀ P).fIsKernel R

end RamanujanPetersson.EtLeray

end

end

-- ===== S4.Def_RP_EtPBC_B_RshA =====
section

/-!
# S4-EtPBC-B, D2: `P4` for the relative affine line and the coordinate projections of `A^n`

* `rshriek_stalk_A1`: `(R^q f_! F)_s ≃+ H^q_c(X_s, F|X_s)` for `f : A^1_S ⟶ S` with its compactification
  `A1.cptOver K gS` (`P^1_S`), at `K`-rational `s` (`good_qV`);
* instances `IsNoetherian (An K n)`, `LocallyOfFiniteType (An.toSpecK K n)`;
* **`rshriek_stalk_An`**: the same for the coordinate projection `A^(n+1) ⟶ A^n` (`An.projCpt`).
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits

noncomputable section

namespace RamanujanPetersson.EtPBC

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtPBC.Z3

section A1

variable (K : Type) [Field K] [IsAlgClosed K] (Λ : Type) [CommRing Λ] [IsNoetherianRing Λ] [Finite Λ]
  (p : ℕ) [ExpChar K p] [PerfectRing K p] (l : ℕ) [Fact l.Prime] (hl : (l : K) ≠ 0) (m : ℕ)
  (hΛ : ∀ x : Λ, (l ^ m) • x = 0) {S : Scheme.{0}} [IsNoetherian S] (gS : S ⟶ Spec (CommRingCat.of K))
  [LocallyOfFiniteType gS] (s : GeomPt S) [IsIso (s.pt ≫ gS)]

include p l hl m hΛ in
theorem good_cptOver : PBCGood Λ (A1.cptOver K gS).fbar s := good_qV K Λ p l hl m hΛ gS s

end A1

section An

end An

section AnProj

end AnProj

end RamanujanPetersson.EtPBC

end

end

-- ===== S4.Def_RP_EtPBC_C1_IsoG =====
section

/-!
# S4-EtPBC-C1, part 4: the generic base change morphism is an isomorphism when `β` is one and `Lc`
preserves injectives

Then `Lc I` is an injective resolution of `Lc X` (`EtCompact.injResMap`), the lift `Lc I ⟶ Lc I` is homotopic to
the identity (`descRHomotopy`), and `bcMorRes` is a composite of isomorphisms. **`isIso_bcMorGen`**.
-/

set_option autoImplicit false

open CategoryTheory Limits

noncomputable section

namespace RamanujanPetersson.EtPBC.C1

universe v₁ v₂ v₃ v₄ u₁ u₂ u₃ u₄

variable {C : Type u₁} [Category.{v₁} C] [Abelian C] {D : Type u₂} [Category.{v₂} D] [Abelian D]
  {C' : Type u₃} [Category.{v₃} C'] [Abelian C'] {D' : Type u₄} [Category.{v₄} D'] [Abelian D']
  (R : C ⥤ D) [R.Additive] (R' : C' ⥤ D') [R'.Additive]
  (Lc : C ⥤ C') [Lc.Additive] [Lc.PreservesHomology] [Lc.PreservesMonomorphisms]
  (Ld : D ⥤ D') [Ld.Additive] [Ld.PreservesHomology]
  (β : R ⋙ Ld ⟶ Lc ⋙ R')

set_option backward.isDefEq.respectTransparency false in
/-- **The base change morphism is an isomorphism** if `β` is one and `Lc` preserves injectives. -/
theorem isIso_bcMorGen [Lc.PreservesInjectiveObjects] [IsIso β] [HasInjectiveResolutions C]
    [HasInjectiveResolutions C'] (q : ℕ) (X : C) : IsIso (bcMorGen R R' Lc Ld β q X) := by
  rw [bcMorGen_eq R R' Lc Ld β q (injectiveResolution X) (EtCompact.injResMap Lc (injectiveResolution X))]
  have hb : IsIso (HomologicalComplex.homologyMap (betaCx R R' Lc Ld β (injectiveResolution X).cocomplex) q) := by
    rw [← HomologicalComplex.homologyFunctor_map]
    infer_instance
  simp only [bcMorRes, HomologicalComplex.homologyMap_comp, homologyMap_liftLc_self, Category.comp_id]
  infer_instance

end RamanujanPetersson.EtPBC.C1

end

end

-- ===== S4.Def_RP_EtPBC_C1_IsoB =====
section

/-!
# S4-EtPBC-C1, part 5: the base change morphism is an isomorphism along isomorphisms

* `isIso_mate_of_equiv` (generic): the mate of an iso square is an iso when the two "horizontal" adjunctions
  have invertible units and counits (via Mathlib's `iterated_mateEquiv_conjugateEquiv`).
* `isIso_bcCell_of_isIso`: `bcCell` is an iso when `ιX`, `ιY` are isomorphisms of schemes.
* `isIso_bcMorSq_of_isIso`, **`isIso_bcMor`**: `bcMor c g q F` is an iso whenever `g` is an isomorphism.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits

noncomputable section

namespace RamanujanPetersson.EtPBC.C1

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtPBC.EtMV

universe u v₁ v₂ v₃ v₄ u₁ u₂ u₃ u₄

section Generic

end Generic

variable (Λ : Type u) [CommRing Λ]

section Sq

variable {X Y Xs Ys : Scheme.{u}} (ιX : Xs ⟶ X) (ιY : Ys ⟶ Y) (h : X ⟶ Y) (h' : Xs ⟶ Ys)
  (w : h' ≫ ιY = ιX ≫ h)

/-- **`bcMorSq` is an iso along isomorphisms `ιX`, `ιY`.** -/
theorem isIso_bcMorSq_of_isIso [IsIso ιX] [IsIso ιY] (q : ℕ) (G : EtSh Λ X) :
    IsIso (bcMorSq Λ ιX ιY h h' w q G) :=
  isIso_bcMorGen (push h Λ) (push h' Λ) (pull ιX Λ) (pull ιY Λ) (bcCell Λ ιX ιY h h' w) q G

end Sq

end RamanujanPetersson.EtPBC.C1

end

end

-- ===== S4.Def_RP_EtPBC_C2_HPullG =====
section

/-! # S4-EtPBC-C2, part 5a: pull-back on `Ext` along an exact functor (generic)

For an exact functor `L : C ⥤ C'` of abelian categories and `u : A' ⟶ L A`:
* `extPullHom L u n : Ext^n(A, M) →+ Ext^n(A', L M)`, `x ↦ u^* L(x)` (from `Functor.mapExtAddHom`, `Ext.precomp`);
  `extPullHom_apply`, `extPullHom_bijective` (for `u` an isomorphism and `L` bijective on `Ext`),
  `extPullHom_natural` (in `M`);
* `extPullEquiv L u n hL : Ext^n(A, M) ≃+ Ext^n(A', L M)`, `extPullEquiv_apply`, `extPullEquiv_natural`;
* `hExtOf T h`: the `HasExt` instance of a type `T = Ext X Y n`.
All `HasExt` instances are implicit binders, so a concrete instantiation carries exactly the instance terms of
its concrete statement (kernel cost: `scratch/kb/kernel_tax_raw_hasext.md`).
-/

set_option autoImplicit false

open CategoryTheory Limits Abelian

noncomputable section

namespace RamanujanPetersson.EtPBC.C2

universe u

section Gen
variable {C C' : Type*} [Category C] [Category C'] [Abelian C] [Abelian C']
  (L : C ⥤ C') [L.Additive] [PreservesFiniteLimits L] [PreservesFiniteColimits L]

/-- **`Ext^n(A, M) ≃+ Ext^n(A', L M)`** from bijectivity of `L` on `Ext` (generic: the `AddHomClass` and
bijectivity proofs are checked here once, over abstract categories). -/
def extPullEquiv {hC : HasExt.{u} C} {hC' : HasExt.{u} C'} {hC₂ : HasExt.{u} C} {hC₂' : HasExt.{u} C'}
    {hC₃ : HasExt.{u} C} {A M : C} {A' : C'} (u : A' ⟶ L.obj A) [IsIso u] (n : ℕ)
    (hL : Function.Bijective (fun x : @Ext.{u} C _ _ hC₃ A M n =>
      @Ext.mapExactFunctor C _ _ C' _ _ L _ _ _ hC₂ hC₂' A M n x)) :
    Ext.{u} A M n ≃+ Ext.{u} A' (L.obj M) n :=
  AddEquiv.ofBijective (extPullHom (hC := hC) (hC' := hC') L u n) (extPullHom_bijective L u n hL)

theorem extPullEquiv_apply {hC : HasExt.{u} C} {hC' : HasExt.{u} C'} {hC₂ : HasExt.{u} C}
    {hC₂' : HasExt.{u} C'} {hC₃ : HasExt.{u} C} {A M : C} {A' : C'} (u : A' ⟶ L.obj A) [IsIso u] (n : ℕ)
    (hL : Function.Bijective (fun x : @Ext.{u} C _ _ hC₃ A M n =>
      @Ext.mapExactFunctor C _ _ C' _ _ L _ _ _ hC₂ hC₂' A M n x)) (x : Ext.{u} A M n) :
    extPullEquiv (hC := hC) (hC' := hC') L u n hL x = (Ext.mk₀ u).comp (x.mapExactFunctor L) (zero_add n) :=
  rfl

end Gen

end RamanujanPetersson.EtPBC.C2

end

end

-- ===== S4.Def_RP_EtPBC_C2_FibBC =====
section

/-! # S4-EtPBC-C2, part 6: fibre transport for base-changed compactifications (FIB-TR)

For `c₀ : Cpt f₀` over `B`, `gS : S ⟶ B` and a geometric point `s` of `S` with `s.pt ≫ gS` an isomorphism (a
`K`-rational point when `B = Spec K`), the fibre `fibCpt (c₀.baseChange gS) s` is isomorphic, as compactification
data, to `c₀` (`fibBCIso`, by pullback pasting); hence `H^n_c` of the fibre is `H^n_c` for `c₀`
(`hcTr (fibBCIso c₀ gS s)`, file C2_HcTr). Cases:
`A1.cptOver K gS` (fibres `A1.cpt K`, `fibA1Iso`) and `An.projCpt K n`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits

noncomputable section

namespace RamanujanPetersson.EtPBC.C2

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtPBC RamanujanPetersson.EtCompact
  RamanujanPetersson.EtPBC.C1

universe u

section Gen

end Gen

section FibBC
variable {X₀ B S : Scheme.{u}} {f₀ : X₀ ⟶ B} (c₀ : Cpt f₀) (gS : S ⟶ B) (s : GeomPt S)

variable [IsIso (s.pt ≫ gS)]

instance isIso_fibBC_X : IsIso (cptιX (c₀.baseChange gS) s ≫ pullback.fst f₀ gS) :=
  (isPb_X c₀ gS s).isIso_fst_of_isIso

/-- **The fibre of a base-changed compactification at a rational point is the original one** (pullback pasting,
`s.pt ≫ gS` an isomorphism). -/
def fibBCIso : CptIso (fibCpt (c₀.baseChange gS) s) c₀ where
  eX := asIso (cptιX (c₀.baseChange gS) s ≫ pullback.fst f₀ gS)
  eB := asIso (s.pt ≫ gS)
  eZ := asIso (cptιZ (c₀.baseChange gS) s ≫ pullback.fst (c₀.i ≫ c₀.fbar) gS)
  eP := asIso (fibι (c₀.baseChange gS).fbar s ≫ pullback.fst c₀.fbar gS)
  hj := (isPb_X c₀ gS s).w.symm
  hi := (isPb_Z c₀ gS s).w.symm
  hf := (isPb_P c₀ gS s).w.symm

theorem fibBCIso_eX : (fibBCIso c₀ gS s).eX.hom = cptιX (c₀.baseChange gS) s ≫ pullback.fst f₀ gS := rfl

end FibBC

section A1
variable (K : Type u) [Field K] {S : Scheme.{u}} (gS : S ⟶ Spec (CommRingCat.of K)) (s : GeomPt S)
  [IsIso (s.pt ≫ gS)]

/-- **Fibres of `A^1_S ⊆ P^1_S` at rational points are `A1.cpt K`.** -/
def fibA1Iso : CptIso (fibCpt (A1.cptOver K gS) s) (A1.cpt K) := fibBCIso (A1.cpt K) gS s

end A1

end RamanujanPetersson.EtPBC.C2

end

end

-- ===== S4.Def_RP_EtPBC_C3_Tw =====
section

/-!
# S4-EtPBC-C3, part 1: the Tate twists `Λ(n)` (row TW; the single definition of the project)

`K` a field, `N = l^m` with `N Λ = 0`. `T := μ_N(K) ⊗_ℤ Λ` (written `Λ ⊗[ℤ] μ_N(K)` so that `Λ` acts on the
left factor); `Λ(n)` is the constant sheaf with value `T^{⊗n}` (`n ≥ 0`) or `(T^{⊗(-n)})^∨` (`n < 0`).

* `twTEquiv hζ : T ≃ₗ[Λ] Λ` for a primitive `N`-th root of unity `ζ` (`λ ⊗ ζ^k ↦ kλ`); `T` is free of rank one;
* `twM n` (the value of `Λ(n)`), `twMTriv hζ n : twM n ≅ Λ`;
* **`tw K Λ N X n`** (`Λ(n)` on `X`), `twPull f n : f^* Λ(n) ≅ Λ(n)`, `twTriv hζ X n : Λ(n) ≅ Λ`,
  **`twTens X a b : Λ(a) ⊗ Λ(b) ≅ Λ(a + b)`** (through the trivialisations at a chosen root `zeta0`; this is the
  canonical isomorphism, since `twMTriv` at `ζ^u` is `u^(-n)` times `twMTriv` at `ζ`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open CategoryTheory MonoidalCategory TensorProduct AlgebraicGeometry

noncomputable section

namespace RamanujanPetersson.EtPBC.C3

open RamanujanPetersson.EtSheaves

universe u

section Mod

variable (K : Type u) [Field K] (Λ : Type u) [CommRing Λ] (N : ℕ)

variable {K Λ N} [NeZero N] {ζ : K} (hζ : IsPrimitiveRoot ζ N) (hΛ : ((N : ℕ) : Λ) = 0)

theorem exists_eq_zsmul (a : MuA K N) : ∃ k : ℤ, a = k • zetaA hζ ∧ chi hζ hΛ a = k := by
  obtain ⟨k, hk⟩ := ZMod.intCast_surjective (dlog hζ a)
  refine ⟨k, ?_, ?_⟩
  · rw [← (dlog hζ).symm_apply_apply a, ← hk, zetaA, ← map_zsmul, zsmul_one]
  · rw [chi, AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom, ← hk, castZ_intCast]

theorem fwdZ_tmul (r : Λ) (a : MuA K N) : fwdZ hζ hΛ (r ⊗ₜ a) = r * chi hζ hΛ a := by
  show TensorProduct.lift ((LinearMap.mul ℤ Λ).compl₂ (chi hζ hΛ).toIntLinearMap) (r ⊗ₜ a) = _
  rw [TensorProduct.lift.tmul, LinearMap.compl₂_apply, LinearMap.mul_apply',
    AddMonoidHom.coe_toIntLinearMap]

/-- `T → Λ`, `Λ`-linear. -/
def fwd : TwT K Λ N →ₗ[Λ] Λ where
  toFun := fwdZ hζ hΛ
  map_add' := (fwdZ hζ hΛ).map_add
  map_smul' s x := by
    induction x using TensorProduct.induction_on with
    | zero => rw [smul_zero, map_zero, smul_zero]
    | tmul r a => rw [TensorProduct.smul_tmul', fwdZ_tmul, fwdZ_tmul, smul_eq_mul, smul_eq_mul, mul_assoc,
        RingHom.id_apply]
    | add x y hx hy => rw [smul_add, map_add, hx, hy, map_add, smul_add]

end Mod

section Root

end Root

section Sh

end Sh

end RamanujanPetersson.EtPBC.C3

end

end

-- ===== S4.Def_RP_EtPBC_C3_LinA =====
section

/-!
# S4-EtPBC-C3, part 2: the Kummer step of the trace, `Λ`-linear

* `kappa_smul`: `κ(r • c) = r • κ(c)` (naturality `kappa_comp` along `r • 𝟙`);
* **`h1EquivL A K hG : H¹(Spec A, G) ≃ₗ[Λ] H¹_cont(π₁, G_η̄)`** (the `Λ`-linear `h1Equiv`).
`Gm.nonempty_h1EquivL` is in `Def_RP_EtPBC_C3_LinG`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits

noncomputable section

namespace RamanujanPetersson.EtPBC.C3

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtLin
  RamanujanPetersson.EtSheaves.GenBr RamanujanPetersson.EtSheaves.TorSec

section Kappa

variable (A K : Type) [CommRing A] [IsDomain A] [Field K] [Algebra A K] [IsFractionRing A K]
  [IsIntegrallyClosed A] [IsNoetherianRing A] {Λ : Type} [CommRing Λ]

theorem gs_smul_apply' {F G : EtSh Λ (Spec (CommRingCat.of A))} (r : Λ) (φ : F ⟶ G)
    (v : stalk Λ F (genPt A)) : gs A (r • φ) v = r • gs A φ v := by
  show (((geomPtAt (genPt A)).stalkF Λ).map (r • φ)).hom v = _
  rw [Functor.map_smul, ModuleCat.hom_smul, LinearMap.smul_apply]

end Kappa

end RamanujanPetersson.EtPBC.C3

end

end

-- ===== S4.Def_RP_EtLin_PBC =====
section

/-!
# S4-EtLin, PBC: S4-EtPBC-C1's proper base change isomorphisms, `Λ`-linearly

* `pbcEquiv_smul` (from `pbcEquiv_natural` through the upgrade lemma `EtLin.mod_toExt_smul`), **`pbcEquivL`**:
  `(R^q g_* F)_s ≃ₗ[Λ] H^q(P_s, F|P_s)`;
Underlying functions are the additive originals (`AddEquiv.coe_toLinearEquiv`, `rfl`).
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Abelian

noncomputable section

namespace RamanujanPetersson.EtLin

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtPBC RamanujanPetersson.EtCompact RamanujanPetersson.EtPBC.C1

universe u

section Good

variable {Λ : Type u} [CommRing Λ] {P S : Scheme.{u}} (g : P ⟶ S) (s : GeomPt S) [UniversallyClosed g]

/-- **`pbcEquiv` commutes with scalars** (naturality at `r • 𝟙 F` = `smulEnd r F`). -/
theorem pbcEquiv_smul (hg : PBCGood Λ g s) (F : EtSh Λ P) (q : ℕ) (r : Λ)
    (y : (s.stalkF Λ).obj (((push g Λ).rightDerived q).obj F)) :
    pbcEquiv g s hg F q (r • y) = r • pbcEquiv g s hg F q y :=
  mod_toExt_smul ((push g Λ).rightDerived q ⋙ s.stalkF Λ) (pull (fibι g s) Λ)
    (fun N => (pbcEquiv g s hg N q).toAddMonoidHom) (fun f v => pbcEquiv_natural g s hg f q v) r F y

end Good

end RamanujanPetersson.EtLin

end

end

-- ===== S4.Def_RP_EtLeray_HcL =====
section

/-!
# S4-EtLeray, part 13: one-row Leray for compact supports (P5)

For `X := X0 ×_S Y ⟶ Y` with compactifications `c0 : Cpt f0`, `d : Cpt g`, `H_c` of `X` computed by
`c0.prod d` and `R^q f_!` computed by `c0.baseChange g`:
* `prodPr c0 d : P0 ×_S Pd ⟶ Pd`; `hcUnivExtEquiv c F n : H^n_c(X, F) ≃+ H^n(P, c.ext F)`;
* **`hcLerayEquiv`**: if `R^q f_! F = 0` for `q ≠ i`, then `H^m_c(Y, R^i f_! F) ≃+ H^(m+i)_c(X, F)`
  (`Zd` of finite type over a field, proper base change for `P0 ×_S Zd ⟶ Zd` at the closed points off `Y`).
-/

set_option autoImplicit false

open CategoryTheory Limits AlgebraicGeometry

noncomputable section

namespace RamanujanPetersson.EtLeray

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtPBC

universe u

variable {Λ : Type u} [CommRing Λ]

variable {S X0 Y : Scheme.{u}} {f0 : X0 ⟶ S} {g : Y ⟶ S} (c0 : Cpt f0) (d : Cpt g)

/-- `π : P0 ×_S Pd ⟶ Pd`, typed on the ambient of `c0.prod d`. -/
abbrev prodPr : (c0.prod d).P ⟶ d.P := pullback.snd c0.fbar d.fbar

end RamanujanPetersson.EtLeray

end

end


