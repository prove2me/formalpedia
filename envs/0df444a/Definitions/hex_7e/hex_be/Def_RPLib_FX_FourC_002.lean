-- Prove2me | Definitions.hex_7e.hex_be.Def_RPLib_FX_FourC_002
-- name    : RPLib_FX_FourC_002
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-16T14:38:45.705639+00:00
-- url     : https://prove2.me/theorems/7ebeef2f-4607-5be5-9a2d-e27d7c296d15
-- title:
--   Irreducibility of Katz's auxiliary sheaf, library file 002
-- statement:
--   File 002 of the library for the irreducibility of Katz's auxiliary sheaf on the affine plane: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtPBC_C1_PbcCN`: S4-EtPBC-C1, part 20c: naturality of `pbcEquivC` and the `H_c` form `pbcEquivHc`
--   * `S4.Def_RP_EtPBC_C1_Add`: S4-EtPBC-C1, part 0 (row RD-ADD): `R^q f_!` is additive
--   * `S4.Def_RP_EtPBC_C1_RcEx`: S4-EtPBC-C1, part 21: exactness of `R^q f_!` (E0Probe A7, exactness form; REMEDY_v5 row A7-RC)
--   * `S4.Def_RP_EtLin_Tens`: S4-EtLin, Tens: the tensor product of etale sheaves is `Λ`-bilinear
--   * `S4.Def_RP_FourierC_Line`: S4-FourierC, part 1: `G` restricted to the line `b = 0` is `NFT_ψ(F ⊗ L_ψ(T^N))` (K11, step T1)
--   * `S4.Def_RP_FourierC_Seq`: S4-FourierC, part 20: the functor `NFTbar` and its short exact coefficient sequence
--   * `S4.Def_RP_FourierC_Les`: S4-FourierC, part 19: two stalk forms of the long exact sequence of `R^q f_!`
--   * `S4.Def_RP_FourierC_DetL`: S4-FourierC, part 38b (K12 over `E_λ`): `det G₁` is geometrically of finite order
--
--   **Formalization note.** One file of a library formalizing the geometric irreducibility of Katz's auxiliary sheaf $G_1 = R^1\mathrm{pr}_!(\mathcal L_\psi(T^N + aT + bT^e) \otimes \mathrm{pr}_T^*\mathcal F)$ on $\mathbb A^2_K$, where $K$ is an algebraic closure of a finite field of characteristic $p$ and the coefficients are finite local rings of residue characteristic $\ell \ne p$ (étale sheaves of $\Lambda$-modules `EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`), or a discrete valuation ring $\mathcal O$ with fraction field $E$, through lattices with compatible reductions (`KatzLevel`). The results are that $G_1$ is irreducible over $E$ if $\mathcal L_\psi(T^N) \otimes \mathcal F$ is (`irrOver_auxR`, through the naive Fourier transform and Fourier inversion, `isIrrFree_nft`), and that its determinant has finite order on $\pi_1(\mathbb A^2_K)$ (`det_auxR_lat_pow_eq_one`). It builds on the étale sheaf, compact support, proper base change, Artin-Schreier sheaf, naive Fourier transform and cup pairing libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtPBCB_*`, `RPLib_FX_EtPBCC1_*` ... `RPLib_FX_EtPBCC4_*`, `RPLib_FX_Lisse2D_*`, `RPLib_FX_AuxSheaf_*`, `RPLib_FX_FourA_*`, `RPLib_FX_FourB_*`, `RPLib_FX_EtCupA_*`, `RPLib_FX_EtCupB_*`). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   P. Deligne, Cohomologie à supports propres, SGA 4, Exposé XVII; P. Deligne, La formule de dualité globale, SGA 4, Exposé XVIII; P. Deligne, La conjecture de Weil II, Publ. Math. IHES 52 (1980); N. M. Katz, Gauss Sums, Kloosterman Sums, and Monodromy Groups, Annals of Math. Studies 116 (1988); N. M. Katz, L-functions and monodromy: four lectures on Weil II, Adv. Math. 160 (2001)

import Mathlib
import Definitions.hex_d8.hex_f2.Def_RPLib_FX_FourB_001
import Definitions.hex_21.hex_f0.Def_RPLib_FX_FourB_002

/-!
# Irreducibility of Katz's auxiliary sheaf, library file 002

Declarations of the formalization of the geometric irreducibility of Katz's auxiliary sheaf
G_1 = R^1 pr_!(L_psi(T^N + aT + bT^e) tensor pr_T^*F) on the affine plane over an algebraic closure of a finite
field, and of the finite order of its determinant (irrOver_auxR, det_auxR_lat_pow_eq_one): lisse subsheaves and
the naive Fourier transform, Fourier inversion, the restriction to the line b = 0, lattices over a discrete
valuation ring and their reductions, characters of the fundamental group of affine space,
re-hosted declaration by declaration from the library modules below, on top of the étale sheaf, compact
support, proper base change, Artin-Schreier and naive Fourier transform libraries RPLib_FX_EtPBC*,
RPLib_FX_Lisse2D_*, RPLib_FX_AuxSheaf_*, RPLib_FX_FourA_*, RPLib_FX_FourB_* and RPLib_FX_EtCup*. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_EtPBC_C1_PbcCN`: S4-EtPBC-C1, part 20c: naturality of `pbcEquivC` and the `H_c` form `pbcEquivHc`
* `S4.Def_RP_EtPBC_C1_Add`: S4-EtPBC-C1, part 0 (row RD-ADD): `R^q f_!` is additive
* `S4.Def_RP_EtPBC_C1_RcEx`: S4-EtPBC-C1, part 21: exactness of `R^q f_!` (E0Probe A7, exactness form; REMEDY_v5 row A7-RC)
* `S4.Def_RP_EtLin_Tens`: S4-EtLin, Tens: the tensor product of etale sheaves is `Λ`-bilinear
* `S4.Def_RP_FourierC_Line`: S4-FourierC, part 1: `G` restricted to the line `b = 0` is `NFT_ψ(F ⊗ L_ψ(T^N))` (K11, step T1)
* `S4.Def_RP_FourierC_Seq`: S4-FourierC, part 20: the functor `NFTbar` and its short exact coefficient sequence
* `S4.Def_RP_FourierC_Les`: S4-FourierC, part 19: two stalk forms of the long exact sequence of `R^q f_!`
* `S4.Def_RP_FourierC_DetL`: S4-FourierC, part 38b (K12 over `E_λ`): `det G₁` is geometrically of finite order
-/

set_option autoImplicit false

-- ===== S4.Def_RP_EtPBC_C1_PbcCN =====
section

/-!
# S4-EtPBC-C1, part 20c: naturality of `pbcEquivC` and the `H_c` form `pbcEquivHc`

* **`pbcEquivC_natural`**: `pbcEquivC (stalk of R^q f_!(φ) y) = H^q(ext_s (φ|X_s)) (pbcEquivC y)`;
* **`pbcEquivHc c s hg F q : (R^q f_! F)_s ≃+ H^q_c(X_s, F|X_s)`**, the named form of `rshriek_stalk`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits

noncomputable section

namespace RamanujanPetersson.EtPBC.C1

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtPBC RamanujanPetersson.EtCompact

universe u

set_option backward.isDefEq.respectTransparency false

section Shriek

variable {Λ : Type u} [CommRing Λ] {X B : Scheme.{u}} {f : X ⟶ B} (c : Cpt f) (s : GeomPt B)

/-- **Naturality in `F` of `pbcEquivC`** (every degree). -/
theorem pbcEquivC_natural (hg : PBCGood Λ c.fbar s) {F F' : EtSh Λ X} (φ : F ⟶ F') (q : ℕ)
    (y : (s.stalkF Λ).obj ((c.Rshriek Λ q).obj F)) :
    pbcEquivC c s hg F' q (((s.stalkF Λ).map ((c.Rshriek Λ q).map φ)).hom y) =
      Hmap Λ (((fibCpt c s).ext Λ).map ((pull (cptιX c s) Λ).map φ)) q (pbcEquivC c s hg F q y) := by
  show Hiso Λ (extFib c s F') q (pbcEquiv c.fbar s hg ((c.ext Λ).obj F') q
    (((s.stalkF Λ).map (((push c.fbar Λ).rightDerived q).map ((c.ext Λ).map φ))).hom y)) = _
  rw [pbcEquiv_natural]
  exact hiso_hmap _ _ _ _ (extFib_natural c s φ) q _

end Shriek

end RamanujanPetersson.EtPBC.C1

end

end

-- ===== S4.Def_RP_EtPBC_C1_Add =====
section

/-!
# S4-EtPBC-C1, part 0 (row RD-ADD): `R^q f_!` is additive

`Functor.rightDerived` of an additive functor is additive (`EtLeray.rightDerived_additive`, a global instance:
Mathlib 0df444a has no `Additive` instance for `injectiveResolutions`; the proof uses `rightDerived_map_eq` with
`desc f + desc g`). Hence `R^q f_! = R^q fbar_* ∘ i_* j_!` is additive: it preserves `0`, sums and zero objects,
so short complexes `R^q f_! F' ⟶ R^q f_! F ⟶ R^q f_! F''` can be formed.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits

noncomputable section

namespace RamanujanPetersson.EtPBC.C1

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact

universe u

variable {Λ : Type u} [CommRing Λ] {X B : Scheme.{u}} {f : X ⟶ B} (c : Cpt f)

/-- **RD-ADD**: `R^q f_!` is additive. -/
instance rshriek_additive (q : ℕ) : (c.Rshriek Λ q).Additive := by
  unfold Cpt.Rshriek
  infer_instance

/-- The image under `R^q f_!` of a short complex. -/
abbrev rshriekSC (q : ℕ) (S : ShortComplex (EtSh Λ X)) : ShortComplex (EtSh Λ B) :=
  S.map (c.Rshriek Λ q)

end RamanujanPetersson.EtPBC.C1

end

end

-- ===== S4.Def_RP_EtPBC_C1_RcEx =====
section

/-!
# S4-EtPBC-C1, part 21: exactness of `R^q f_!` (E0Probe A7, exactness form; REMEDY_v5 row A7-RC)

For a short exact `0 ⟶ F' ⟶ F ⟶ F'' ⟶ 0` of etale sheaves on `X` and `c : Cpt f`, `f : X ⟶ B`:

* **`rshriek_stalk_exact`**: at a geometric point `s` with `PBCGood Λ c.fbar s`, the stalk sequence
  `(R^q f_! F')_s ⟶ (R^q f_! F)_s ⟶ (R^q f_! F'')_s` is exact (from `pbcEquivC_natural` and the
  covariant `Ext` sequence of the fibre);
* **`exact_of_closed`, `mono_of_closed`, `epi_of_closed`**: on a scheme locally of finite type over a field,
  exactness, monos and epis of etale sheaves are detected at closed points (from `isZero_of_closed`);
* **`rshriek_exact`**: if `f` is `PBCGood` at the closed points of `B` (`B` locally of finite type over `K`),
  `R^q f_! F' ⟶ R^q f_! F ⟶ R^q f_! F''` is exact; **`rshriek_mono`**: its left map is a mono when
  `R^p f_! F'' = 0` (`q = p + 1`), and always for `q = 0` (**`rshriek_mono_zero`**); **`rshriek_epi`**: its right map
  is an epi when `R^(q+1) f_! F' = 0`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits

noncomputable section

namespace RamanujanPetersson.EtPBC.C1

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtPBC RamanujanPetersson.EtCompact

universe u

section Transport

variable {X₁ X₂ X₃ Y₁ Y₂ Y₃ : Type*} [AddCommGroup X₁] [AddCommGroup X₂] [AddCommGroup X₃]
  [AddCommGroup Y₁] [AddCommGroup Y₂] [AddCommGroup Y₃]

/-- Exactness (kernel in image) transported along additive equivalences. -/
theorem exact_of_equivs (a : X₁ → X₂) (b : X₂ → X₃) (A : Y₁ → Y₂) (B : Y₂ → Y₃)
    (e₁ : X₁ ≃+ Y₁) (e₂ : X₂ ≃+ Y₂) (e₃ : X₃ ≃+ Y₃)
    (ha : ∀ y, e₂ (a y) = A (e₁ y)) (hb : ∀ y, e₃ (b y) = B (e₂ y))
    (h : ∀ z, B z = 0 → ∃ w, A w = z) : ∀ y, b y = 0 → ∃ x, a x = y := by
  intro y hy
  obtain ⟨w, hw⟩ := h (e₂ y) (by rw [← hb, hy, map_zero])
  exact ⟨e₁.symm w, e₂.injective (by rw [ha, AddEquiv.apply_symm_apply, hw])⟩

/-- Injectivity transported along additive equivalences. -/
theorem injective_of_equivs (a : X₁ → X₂) (A : Y₁ → Y₂) (e₁ : X₁ ≃+ Y₁) (e₂ : X₂ ≃+ Y₂)
    (ha : ∀ y, e₂ (a y) = A (e₁ y)) (h : Function.Injective A) : Function.Injective a :=
  fun y y' hy => e₁.injective (h (by rw [← ha, ← ha, hy]))

/-- Surjectivity transported along additive equivalences. -/
theorem surjective_of_equivs (a : X₁ → X₂) (A : Y₁ → Y₂) (e₁ : X₁ ≃+ Y₁) (e₂ : X₂ ≃+ Y₂)
    (ha : ∀ y, e₂ (a y) = A (e₁ y)) (h : Function.Surjective A) : Function.Surjective a := by
  intro y
  obtain ⟨w, hw⟩ := h (e₂ y)
  exact ⟨e₁.symm w, e₂.injective (by rw [ha, AddEquiv.apply_symm_apply, hw])⟩

end Transport

section ExtGen

open Abelian

/- Kernel cost (laptop): each declaration whose statement mentions `H Λ F n`/`Hmap` costs ~2.5 s (the H/Ext
crossing of kb/lean_kernel_syntactic_hypothesis_match.md); so `hmap_exact₂` is inlined in `rshriek_stalk_exact`. -/
variable {C : Type*} [Category C] [Abelian C] {hE : HasExt C} {A₁ A₂ A₃ : C} (a : A₁ ⟶ A₂) (b : A₂ ⟶ A₃)
  (w : a ≫ b = 0) (Z : C)

/-- `Ext^n(Z, A₁) ⟶ Ext^n(Z, A₂) ⟶ Ext^n(Z, A₃)` is exact. -/
theorem ext_exact₂ (hS : (ShortComplex.mk a b w).ShortExact) (n : ℕ) (x : Ext Z A₂ n)
    (hx : x.comp (Ext.mk₀ b) (add_zero n) = 0) :
    ∃ y : Ext Z A₁ n, y.comp (Ext.mk₀ a) (add_zero n) = x :=
  Ext.covariant_sequence_exact₂ _ hS x hx

/-- `Ext^(p+1)(Z, A₁) ⟶ Ext^(p+1)(Z, A₂)` is injective when `Ext^p(Z, A₃) = 0`. -/
theorem ext_injective (hS : (ShortComplex.mk a b w).ShortExact) (p : ℕ)
    (h0 : ∀ z : Ext Z A₃ p, z = 0) (x x' : Ext Z A₁ (p + 1))
    (h : x.comp (Ext.mk₀ a) (add_zero (p + 1)) = x'.comp (Ext.mk₀ a) (add_zero (p + 1))) : x = x' := by
  have hx : (x - x').comp (Ext.mk₀ a) (add_zero (p + 1)) = 0 := by
    rw [sub_eq_add_neg, Ext.add_comp, Ext.neg_comp, h, add_neg_cancel]
  obtain ⟨z, hz⟩ := Ext.covariant_sequence_exact₁ _ hS (x - x') hx rfl
  rw [← sub_eq_zero, ← hz, h0 z, Ext.zero_comp]

/-- `Ext^p(Z, A₂) ⟶ Ext^p(Z, A₃)` is surjective when `Ext^(p+1)(Z, A₁) = 0`. -/
theorem ext_surjective (hS : (ShortComplex.mk a b w).ShortExact) (p : ℕ)
    (h0 : ∀ z : Ext Z A₁ (p + 1), z = 0) (x : Ext Z A₃ p) :
    ∃ y : Ext Z A₂ p, y.comp (Ext.mk₀ b) (add_zero p) = x :=
  Ext.covariant_sequence_exact₃ _ hS x rfl (h0 _)

end ExtGen

section HGen

variable {Λ : Type u} [CommRing Λ] {Y : Scheme.{u}} {A₁ A₂ A₃ : EtSh Λ Y} (a : A₁ ⟶ A₂) (b : A₂ ⟶ A₃)
  (w : a ≫ b = 0)

/-- `H^(p+1)(A₁) ⟶ H^(p+1)(A₂)` is injective when `H^p(A₃) = 0`. -/
theorem hmap_injective (hS : (ShortComplex.mk a b w).ShortExact) (p : ℕ)
    (h0 : ∀ z : H Λ A₃ p, z = 0) : Function.Injective (Hmap Λ a (p + 1)) :=
  fun x x' h => ext_injective a b w _ hS p h0 x x' h

/-- `H^p(A₂) ⟶ H^p(A₃)` is surjective when `H^(p+1)(A₁) = 0`. -/
theorem hmap_surjective (hS : (ShortComplex.mk a b w).ShortExact) (p : ℕ)
    (h0 : ∀ z : H Λ A₁ (p + 1), z = 0) : Function.Surjective (Hmap Λ b p) :=
  fun x => ext_surjective a b w _ hS p h0 x

end HGen

section Closed

open ZeroObject

end Closed

section RC

variable {Λ : Type u} [CommRing Λ] {X B : Scheme.{u}} {f : X ⟶ B} (c : Cpt f) (s : GeomPt B)

/-- The fibre of a short exact sequence, `ext_s ((-)|X_s)`, is short exact. -/
theorem fibSC_shortExact {S : ShortComplex (EtSh Λ X)} (hS : S.ShortExact) :
    (ShortComplex.mk (((fibCpt c s).ext Λ).map ((pull (cptιX c s) Λ).map S.f))
      (((fibCpt c s).ext Λ).map ((pull (cptιX c s) Λ).map S.g))
      (by rw [← Functor.map_comp, ← Functor.map_comp, S.zero, Functor.map_zero,
        Functor.map_zero])).ShortExact :=
  (hS.map_of_exact (pull (cptιX c s) Λ)).map_of_exact ((fibCpt c s).ext Λ)

/-- **Stalk exactness of `R^q f_!` at a `PBCGood` geometric point.** -/
theorem rshriek_stalk_exact (hg : PBCGood Λ c.fbar s) {S : ShortComplex (EtSh Λ X)}
    (hS : S.ShortExact) (q : ℕ) : ((rshriekSC c q S).map (s.stalkF Λ)).Exact := by
  rw [ShortComplex.moduleCat_exact_iff]
  exact exact_of_equivs _ _ _ _ (pbcEquivC c s hg S.X₁ q) (pbcEquivC c s hg S.X₂ q)
    (pbcEquivC c s hg S.X₃ q) (pbcEquivC_natural c s hg S.f q) (pbcEquivC_natural c s hg S.g q)
    (fun z hz => ext_exact₂ _ _ _ _ (fibSC_shortExact c s hS) q z hz)

/-- Stalk mono: `(R^(p+1) f_! F')_s ⟶ (R^(p+1) f_! F)_s` is injective when `R^p f_! F'' = 0`. -/
theorem rshriek_stalk_mono (hg : PBCGood Λ c.fbar s) {S : ShortComplex (EtSh Λ X)}
    (hS : S.ShortExact) (p : ℕ) (h0 : IsZero ((c.Rshriek Λ p).obj S.X₃)) :
    Mono ((s.stalkF Λ).map ((c.Rshriek Λ (p + 1)).map S.f)) := by
  rw [ModuleCat.mono_iff_injective]
  have : Subsingleton (ToType ((s.stalkF Λ).obj ((c.Rshriek Λ p).obj S.X₃))) :=
    ModuleCat.subsingleton_of_isZero ((s.stalkF Λ).map_isZero h0)
  refine injective_of_equivs _ _ (pbcEquivC c s hg S.X₁ (p + 1)) (pbcEquivC c s hg S.X₂ (p + 1))
    (pbcEquivC_natural c s hg S.f (p + 1)) (hmap_injective _ _ _ (fibSC_shortExact c s hS) p ?_)
  intro z
  rw [← (pbcEquivC c s hg S.X₃ p).apply_symm_apply z,
    Subsingleton.elim ((pbcEquivC c s hg S.X₃ p).symm z) 0, map_zero]

/-- Stalk epi: `(R^q f_! F)_s ⟶ (R^q f_! F'')_s` is surjective when `R^(q+1) f_! F' = 0`. -/
theorem rshriek_stalk_epi (hg : PBCGood Λ c.fbar s) {S : ShortComplex (EtSh Λ X)}
    (hS : S.ShortExact) (q : ℕ) (h0 : IsZero ((c.Rshriek Λ (q + 1)).obj S.X₁)) :
    Epi ((s.stalkF Λ).map ((c.Rshriek Λ q).map S.g)) := by
  rw [ModuleCat.epi_iff_surjective]
  have : Subsingleton (ToType ((s.stalkF Λ).obj ((c.Rshriek Λ (q + 1)).obj S.X₁))) :=
    ModuleCat.subsingleton_of_isZero ((s.stalkF Λ).map_isZero h0)
  refine surjective_of_equivs _ _ (pbcEquivC c s hg S.X₂ q) (pbcEquivC c s hg S.X₃ q)
    (pbcEquivC_natural c s hg S.g q) (hmap_surjective _ _ _ (fibSC_shortExact c s hS) q ?_)
  intro z
  rw [← (pbcEquivC c s hg S.X₁ (q + 1)).apply_symm_apply z,
    Subsingleton.elim ((pbcEquivC c s hg S.X₁ (q + 1)).symm z) 0, map_zero]

variable {K : Type u} [Field K] (gB : B ⟶ Spec (CommRingCat.of K)) [LocallyOfFiniteType gB]

include gB

/-- **E0Probe A7 for `R f_!` (exactness form)**: if `f` is `PBCGood` at the closed points of `B`,
`R^q f_! F' ⟶ R^q f_! F ⟶ R^q f_! F''` is exact. -/
theorem rshriek_exact (hG : ∀ x : B, IsClosed ({x} : Set B) → PBCGood Λ c.fbar (geomPtAt x))
    {S : ShortComplex (EtSh Λ X)} (hS : S.ShortExact) (q : ℕ) : (rshriekSC c q S).Exact :=
  exact_of_closed gB _ fun x hx => rshriek_stalk_exact c (geomPtAt x) (hG x hx) hS q

/-- The left map `R^(p+1) f_! F' ⟶ R^(p+1) f_! F` is a mono when `R^p f_! F'' = 0`. -/
theorem rshriek_mono (hG : ∀ x : B, IsClosed ({x} : Set B) → PBCGood Λ c.fbar (geomPtAt x))
    {S : ShortComplex (EtSh Λ X)} (hS : S.ShortExact) (p : ℕ)
    (h0 : IsZero ((c.Rshriek Λ p).obj S.X₃)) : Mono ((c.Rshriek Λ (p + 1)).map S.f) :=
  mono_of_closed gB _ fun x hx => rshriek_stalk_mono c (geomPtAt x) (hG x hx) hS p h0

/-- The right map `R^q f_! F ⟶ R^q f_! F''` is an epi when `R^(q+1) f_! F' = 0`. -/
theorem rshriek_epi (hG : ∀ x : B, IsClosed ({x} : Set B) → PBCGood Λ c.fbar (geomPtAt x))
    {S : ShortComplex (EtSh Λ X)} (hS : S.ShortExact) (q : ℕ)
    (h0 : IsZero ((c.Rshriek Λ (q + 1)).obj S.X₁)) : Epi ((c.Rshriek Λ q).map S.g) :=
  epi_of_closed gB _ fun x hx => rshriek_stalk_epi c (geomPtAt x) (hG x hx) hS q h0

end RC

end RamanujanPetersson.EtPBC.C1

end

end

-- ===== S4.Def_RP_EtLin_Tens =====
section

/-!
# S4-EtLin, Tens: the tensor product of etale sheaves is `Λ`-bilinear

**instance `MonoidalLinear Λ (EtSh Λ X)`**: `G ◁ (r • f) = r • (G ◁ f)` and `(r • f) ▷ G = r • (f ▷ G)`, checked on
stalks (`hom_ext_stalk`; the stalk functors are monoidal and `Λ`-linear, and `ModuleCat Λ` is monoidal-linear).
Generic helpers `map_whiskerLeft_smul'`, `map_smul_whiskerRight'`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory

noncomputable section

namespace RamanujanPetersson.EtLin

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtPBC

universe u

section Gen

variable {R : Type*} [CommRing R] {C D : Type*} [Category C] [MonoidalCategory C] [Preadditive C] [Linear R C]
  [Category D] [MonoidalCategory D] [Preadditive D] [Linear R D] [MonoidalPreadditive D] [MonoidalLinear R D]
  (F : C ⥤ D) [F.Monoidal] [F.Additive] [F.Linear R]

theorem map_whiskerLeft_smul' (G : C) {A B : C} (r : R) (f : A ⟶ B) :
    F.map (G ◁ (r • f)) = F.map (r • (G ◁ f)) := by
  rw [Functor.map_smul, Functor.Monoidal.map_whiskerLeft, Functor.Monoidal.map_whiskerLeft, Functor.map_smul,
    MonoidalLinear.whiskerLeft_smul, Linear.smul_comp, Linear.comp_smul]

theorem map_smul_whiskerRight' (G : C) {A B : C} (r : R) (f : A ⟶ B) :
    F.map ((r • f) ▷ G) = F.map (r • (f ▷ G)) := by
  rw [Functor.map_smul, Functor.Monoidal.map_whiskerRight, Functor.Monoidal.map_whiskerRight, Functor.map_smul,
    MonoidalLinear.smul_whiskerRight, Linear.smul_comp, Linear.comp_smul]

end Gen

variable {Λ : Type u} [CommRing Λ] {X : Scheme.{u}}

/-- **The tensor product of etale sheaves is `Λ`-bilinear.** -/
instance monoidalLinear_etSh : MonoidalLinear Λ (EtSh Λ X) where
  whiskerLeft_smul := by
    intro G A B r f
    refine hom_ext_stalk (Λ := Λ) fun x => ?_
    haveI : ((geomPtAt x).point.sheafFiber (A := ModuleCat.{u} Λ)).Additive := stalkF_additive' Λ (geomPtAt x)
    haveI : ((geomPtAt x).point.sheafFiber (A := ModuleCat.{u} Λ)).Linear Λ := stalkF_linear (Λ := Λ) (geomPtAt x)
    exact map_whiskerLeft_smul' ((geomPtAt x).point.sheafFiber (A := ModuleCat.{u} Λ)) G r f
  smul_whiskerRight := by
    intro r A B f G
    refine hom_ext_stalk (Λ := Λ) fun x => ?_
    haveI : ((geomPtAt x).point.sheafFiber (A := ModuleCat.{u} Λ)).Additive := stalkF_additive' Λ (geomPtAt x)
    haveI : ((geomPtAt x).point.sheafFiber (A := ModuleCat.{u} Λ)).Linear Λ := stalkF_linear (Λ := Λ) (geomPtAt x)
    exact map_smul_whiskerRight' ((geomPtAt x).point.sheafFiber (A := ModuleCat.{u} Λ)) G r f

end RamanujanPetersson.EtLin

end

end

-- ===== S4.Def_RP_FourierC_Line =====
section

/-!
# S4-FourierC, part 1: `G` restricted to the line `b = 0` is `NFT_ψ(F ⊗ L_ψ(T^N))` (K11, step T1)

On `A^2_K = Spec K[z₀, z₁]` with `G_q = auxR F N e q = R^q pr_!(L_ψ(T^N + z₀·T + z₁·T^e) ⊗ pr_T^* F)`
(S4-AuxSheaf) and the naive Fourier transform `NFT_q M = R^q pr_!(L_ψ(T·s) ⊗ pr_T^* M)` (S4-FourierA):

* `lineShiftIso` : `lineSh P l' M ≅ lineSh 0 l' (L_ψ(P) ⊗ M)` — a constant term of the kernel moves into the
  coefficient sheaf;
* `auxLineIso` : for every line `g : A¹_s ⟶ A^2` with `g^* z₀ = a₁ + s·b₁`, `g^* z₁ = a₂ + s·b₂`,
  `g^* G_1 ≅ R^1 pr_!(lineSh (T^N + a₁T + a₂T^e) (b₁T + b₂T^e) F)`;
* **`auxLine0Iso`** : on the line `b = 0` (`z₀ = s`, `z₁ = 0`, i.e. `line K 2 0 ![1, 0]`),
  `g^* G_1 ≅ NFT_1 (L_ψ(T^N) ⊗ F)` (Katz p.26).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory Polynomial

noncomputable section

namespace RamanujanPetersson.FourierC

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtPBC
  RamanujanPetersson.EtLpsi RamanujanPetersson.EtOrth RamanujanPetersson.EtFinite
  RamanujanPetersson.Lisse2D RamanujanPetersson.AuxSheaf RamanujanPetersson.FourierA
  RamanujanPetersson.EtPBC.C4

variable (Fq : Type) [Field Fq] [Fintype Fq] (K : Type) [Field K] [IsAlgClosed K] [Algebra Fq K]
  [Algebra.IsAlgebraic Fq K] (Λ : Type) [CommRing Λ] [IsNoetherianRing Λ] [Finite Λ] (ψ : AddChar Fq Λ)
  (p : ℕ) [ExpChar K p] [PerfectRing K p] (l : ℕ) [Fact l.Prime] (hl : (l : K) ≠ 0) (m : ℕ)
  (hΛ : ∀ x : Λ, (l ^ m) • x = 0)

section Shift

omit [IsAlgClosed K] [Algebra.IsAlgebraic Fq K] [IsNoetherianRing Λ] [Finite Λ] in
/-- The kernel splits off its constant term: `P(T) + s·l'(T) = pr_T^* P + (0 + s·l'(T))`. -/
theorem linP_shift (P l' : Γ(A1 K, ⊤)) :
    linP K (A1.toSpecK K) P l' = liftP K (A1.toSpecK K) P + linP K (A1.toSpecK K) 0 l' := by
  simp [linP, liftP]

omit [IsAlgClosed K] [Algebra.IsAlgebraic Fq K] [IsNoetherianRing Λ] [Finite Λ] in
/-- The `F_q`-structure of `A¹ × A¹` through the second factor. -/
theorem snd_ιA :
    (pullback.snd (A1.toSpecK K) (A1.toSpecK K)).appTop.hom.comp (ιA Fq K[X]) =
      ιP Fq K (A1.toSpecK K) := by
  rw [← ιOf_A1 Fq K, ιOf_comp]

/-- `L_ψ(P(T)) ⊗ pr_T^* M ≅ pr_T^*(L_ψ(P) ⊗ M)` on `A¹_T × A¹_s`, written in the `fovSh` coordinates. -/
def fovShiftIso (P l' : Γ(A1 K, ⊤)) (M : EtSh Λ (A1 K)) :
    fovSh Fq K Λ ψ (A1.toSpecK K) P l' M ≅
      fovSh Fq K Λ ψ (A1.toSpecK K) 0 l' (Lpsi Fq Λ ψ (A1 K) (ιA Fq K[X]) P ⊗ M) :=
  whiskerRightIso
      (lpsiCongr Fq Λ ψ rfl (linP_shift K P l') ≪≫
        sumIso Fq Λ ψ _ (ιP Fq K (A1.toSpecK K)) _ _ ≪≫ tensSwap _ _) _ ≪≫
    α_ _ _ _ ≪≫
    whiskerLeftIso _
      (whiskerRightIso
          (pullLpsiIso Fq Λ ψ (pullback.snd (A1.toSpecK K) (A1.toSpecK K)) (ιA Fq K[X]) P ≪≫
            lpsiCongr Fq Λ ψ (snd_ιA Fq K) rfl).symm _ ≪≫
        (pullTensIsoGen Λ (pullback.snd (A1.toSpecK K) (A1.toSpecK K)) _ _).symm)

/-- **The shift of the line kernel**: `lineSh P l' M ≅ lineSh 0 l' (L_ψ(P) ⊗ M)`. -/
def lineShiftIso (P l' : Γ(A1 K, ⊤)) (M : EtSh Λ (A1 K)) :
    lineSh Fq K Λ ψ P l' M ≅
      lineSh Fq K Λ ψ 0 l' (Lpsi Fq Λ ψ (A1 K) (ιA Fq K[X]) P ⊗ M) :=
  (pull (pullbackSymmetry (A1.toSpecK K) (A1.toSpecK K)).hom Λ).mapIso (fovShiftIso Fq K Λ ψ P l' M)

/-- `lineSh` depends on the kernel data only through the two sections. -/
def lineShCongr {P P' l' l'' : Γ(A1 K, ⊤)} (hP : P = P') (hl' : l' = l'') (M : EtSh Λ (A1 K)) :
    lineSh Fq K Λ ψ P l' M ≅ lineSh Fq K Λ ψ P' l'' M :=
  eqToIso (by rw [hP, hl'])

end Shift

section Line

variable (g : A1 K ⟶ AnP K 2) [LocallyOfFiniteType (g ≫ AnP.toSpecK K 2)]
  (hg : g ≫ AnP.toSpecK K 2 = A1.toSpecK K)

include p hl hΛ hg in
/-- **The restriction of `G_1` to a line**: `g^* G_1 ≅ R^1 pr_!(lineSh (T^N + a₁T + a₂T^e) (b₁T + b₂T^e) F)`
for every line `g` with `g^* z₀ = a₁ + s·b₁` and `g^* z₁ = a₂ + s·b₂`. -/
def auxLineIso (F : EtSh Λ (A1 K)) (N e : ℕ) (a₁ b₁ a₂ b₂ : K)
    (h₁ : g.appTop.hom (zc K 0) = γA K[X] (C a₁ + X * C b₁))
    (h₂ : g.appTop.hom (zc K 1) = γA K[X] (C a₂ + X * C b₂)) :
    (pull g Λ).obj (auxR Fq K Λ ψ F N e 1) ≅
      (((A1.cpt K).baseChange (A1.toSpecK K)).Rshriek Λ 1).obj
        (lineSh Fq K Λ ψ (γA K[X] (X ^ N + C a₁ * X + C a₂ * X ^ e))
          (γA K[X] (C b₁ * X + C b₂ * X ^ e)) F) :=
  lineBcIso K Λ p l hl m hΛ (AnP.toSpecK K 2) g hg 1
      (famSh Fq K Λ ψ (AnP.toSpecK K 2) (g2Fn K N e) F) ≪≫
    (((A1.cpt K).baseChange (A1.toSpecK K)).Rshriek Λ 1).mapIso
      (lineFamIso Fq K Λ ψ (AnP.toSpecK K 2) g hg (g2Fn K N e) F _ _
        (lineMap_famFn K (AnP.toSpecK K 2) g hg (X ^ N) X (X ^ e) (zc K 0) (zc K 1)
          a₁ b₁ a₂ b₂ h₁ h₂))

end Line

end RamanujanPetersson.FourierC

end

end

-- ===== S4.Def_RP_FourierC_Seq =====
section

/-!
# S4-FourierC, part 20: the functor `NFTbar` and its short exact coefficient sequence

`lBarF : M ↦ pr₁^* M ⊗ L_ψ(-xy)` is exact and `TB q := R^q pr_! ∘ lBarF` satisfies `TB q M ≅ NFTbar_q M`
(`tbIso`, from `FourierB.lineShBarIso`).
* `lBarF_shortExact`: `lBarF` maps short exact sequences to short exact sequences;
* `goodA1`: proper base change holds at the closed points;
* `nftbar_isZero_zero`, `nftbar_isZero_three`: `NFTbar_0 M = 0` (`M` lisse) and `NFTbar_q M = 0` for `q ≥ 3`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory Polynomial

noncomputable section

namespace RamanujanPetersson.FourierC

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtPBC
  RamanujanPetersson.EtPBC.C1 RamanujanPetersson.EtLpsi RamanujanPetersson.EtOrth RamanujanPetersson.FourierA
  RamanujanPetersson.FourierB

variable (Fq : Type) [Field Fq] [Fintype Fq] (K : Type) [Field K] [IsAlgClosed K] [Algebra Fq K]
  [Algebra.IsAlgebraic Fq K] (Λ : Type) [CommRing Λ] [IsNoetherianRing Λ] [Finite Λ] (ψ : AddChar Fq Λ)

variable (p : ℕ) [ExpChar K p] [PerfectRing K p] (l : ℕ) [Fact l.Prime] (hl : (l : K) ≠ 0) (m : ℕ)
  (hΛ : ∀ x : Λ, (l ^ m) • x = 0)

include p hl hΛ in
/-- `NFTbar_q M = 0` for `q ≥ 3`. -/
theorem nftbar_isZero_three (M : EtSh Λ (A1 K)) (n : ℕ) : IsZero (NFTbar Fq K Λ ψ (n + 3) M) :=
  isZero_rshriek_A1_add_three K Λ p l hl m hΛ (A1.toSpecK K) _ n

end RamanujanPetersson.FourierC

end

end

-- ===== S4.Def_RP_FourierC_Les =====
section

/-!
# S4-FourierC, part 19: two stalk forms of the long exact sequence of `R^q f_!`

For `0 ⟶ X₁ ⟶ X₂ ⟶ X₃ ⟶ 0` and a `PBCGood` geometric point `s`:
* `rshriek_stalk_surjective`: `(R^q X₂)_s ⟶ (R^q X₃)_s` is surjective when `(R^(q+1) X₁)_s = 0` (the hypothesis is at
  `s` only, unlike `EtPBC.C1.rshriek_stalk_epi`);
* `rshriek_stalk_succ_isZero`: conversely, if that map is surjective and `(R^(q+1) X₂)_s = 0`, then
  `(R^(q+1) X₁)_s = 0`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits

noncomputable section

namespace RamanujanPetersson.FourierC

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtPBC RamanujanPetersson.EtCompact
  RamanujanPetersson.EtPBC.C1 Abelian

section ExtGen

variable {C : Type*} [Category C] [Abelian C] {hE : HasExt C} {A₁ A₂ A₃ : C} (a : A₁ ⟶ A₂) (b : A₂ ⟶ A₃)
  (w : a ≫ b = 0) (Z : C)

/-- `Ext^(q+1)(Z, A₁) = 0` when `Ext^q(Z, A₂) ⟶ Ext^q(Z, A₃)` is onto and `Ext^(q+1)(Z, A₂) = 0`. -/
theorem ext_succ_eq_zero (hS : (ShortComplex.mk a b w).ShortExact) (q : ℕ)
    (hsurj : ∀ x : Ext Z A₃ q, ∃ y : Ext Z A₂ q, y.comp (Ext.mk₀ b) (add_zero q) = x)
    (x : Ext Z A₁ (q + 1)) (hx : x.comp (Ext.mk₀ a) (add_zero (q + 1)) = 0) : x = 0 := by
  obtain ⟨z, hz⟩ := Ext.covariant_sequence_exact₁ _ hS x hx rfl
  obtain ⟨y, hy⟩ := hsurj z
  have h0 : (Ext.mk₀ b).comp hS.extClass (zero_add 1) = 0 := hS.comp_extClass
  rw [← hz, ← hy, Ext.comp_assoc_of_second_deg_zero, h0, Ext.comp_zero]

end ExtGen

variable {Λ : Type} [CommRing Λ] {X B : Scheme.{0}} {f : X ⟶ B} (c : Cpt f) (s : GeomPt B)

/-- `(R^q X₂)_s ⟶ (R^q X₃)_s` is surjective when `(R^(q+1) X₁)_s = 0`. -/
theorem rshriek_stalk_surjective (hg : PBCGood Λ c.fbar s) {S : ShortComplex (EtSh Λ X)} (hS : S.ShortExact)
    (q : ℕ) (h0 : IsZero ((s.stalkF Λ).obj ((c.Rshriek Λ (q + 1)).obj S.X₁))) :
    Function.Surjective ((s.stalkF Λ).map ((c.Rshriek Λ q).map S.g)).hom := by
  have : Subsingleton (ToType ((s.stalkF Λ).obj ((c.Rshriek Λ (q + 1)).obj S.X₁))) :=
    ModuleCat.subsingleton_of_isZero h0
  refine surjective_of_equivs _ _ (pbcEquivC c s hg S.X₂ q) (pbcEquivC c s hg S.X₃ q)
    (pbcEquivC_natural c s hg S.g q) (hmap_surjective _ _ _ (fibSC_shortExact c s hS) q ?_)
  intro z
  rw [← (pbcEquivC c s hg S.X₁ (q + 1)).apply_symm_apply z,
    Subsingleton.elim ((pbcEquivC c s hg S.X₁ (q + 1)).symm z) 0, map_zero]

end RamanujanPetersson.FourierC

end

end

-- ===== S4.Def_RP_FourierC_DetL =====
section

/-!
# S4-FourierC, part 38b (K12 over `E_λ`): `det G₁` is geometrically of finite order

* `card_residueUnits_eq`: the residue fields of `O` and of `O / ϖ ^ n` have the same number of units;
* `auxR_gen_basis`: the generic stalk of `G₁` is free of rank `r`;
* **`det_auxR_lat_pow_eq_one`** (Katz p. 27): `det (g | TG) ^ #k_λˣ = 1` for `g ∈ π₁(A²_K)`, `TG` the lattice of `G₁`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory Polynomial

noncomputable section

namespace RamanujanPetersson.FourierC

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtPBC RamanujanPetersson.EtLpsi RamanujanPetersson.FourierA RamanujanPetersson.AuxSheaf RamanujanPetersson.EtFinite

theorem card_residueUnits_eq {O : Type*} {Λ : Type*} [CommRing O] [IsLocalRing O] [CommRing Λ] [IsLocalRing Λ]
    (φ : O →+* Λ) (hφ : Function.Surjective φ) :
    Nat.card (IsLocalRing.ResidueField Λ)ˣ = Nat.card (IsLocalRing.ResidueField O)ˣ := by
  have hloc : IsLocalHom φ := IsLocalHom.of_surjective φ hφ
  have hs : Function.Surjective (IsLocalRing.ResidueField.map φ) := fun x => by
    obtain ⟨y, rfl⟩ := IsLocalRing.residue_surjective x
    obtain ⟨a, rfl⟩ := hφ y
    exact ⟨IsLocalRing.residue O a, rfl⟩
  let e := RingEquiv.ofBijective (IsLocalRing.ResidueField.map φ) ⟨RingHom.injective _, hs⟩
  exact Nat.card_congr (Units.mapEquiv e.symm.toMulEquiv).toEquiv

end RamanujanPetersson.FourierC

end

end


