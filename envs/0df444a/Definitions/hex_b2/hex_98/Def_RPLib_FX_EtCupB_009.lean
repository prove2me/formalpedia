-- Prove2me | Definitions.hex_b2.hex_98.Def_RPLib_FX_EtCupB_009
-- name    : RPLib_FX_EtCupB_009
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-16T09:08:54.488475+00:00
-- url     : https://prove2.me/theorems/b2983dbe-86b9-5404-8e28-4eb2da582cdd
-- title:
--   Duality for the cup pairing on the affine line, library file 009
-- statement:
--   File 009 of the library for the duality of the cup product pairing on the affine line: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtH2C_Io1`: S4-EtH2-C (S, part 2): `ι_M : M ≃ T(M)` for a right exact `Λ`-linear functor `T` with `T(Λ) ≃ Λ`
--   * `S4.Def_RP_EtH2C_HcFn`: S4-EtH2-C (S, part 3a): cohomological functors on an abelian category, and constant sheaves
--   * `S4.Def_RP_EtH2C_Tm`: S4-EtH2-C phase T (Tm): the tame character of local data, and `G / G_1` is cyclic
--   * `S4.Def_RP_EtH2C_TmL`: S4-EtH2-C phase T (TmL): finite-level tame quotients are cyclic
--   * `S4.Def_RP_EtH2C_Fin1`: S4-EtH2-C (F7, generic part): cocycles on cyclic-by-`K` groups and on pro-(unit) subgroups
--
--   **Formalization note.** One file of a library formalizing the duality of compactly supported cohomology on the affine line for étale sheaves of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`), where $K$ is an algebraic closure of a finite field of characteristic $p$ and $\Lambda$ is a finite self-injective local ring killed by a power of a prime $\ell \ne p$. The result is that for a lisse sheaf $M$ of projective $\Lambda$-modules on $\mathbb A^1_K$ that has no invariants under the wild inertia at infinity (`EtH2W.WInf`) and whose groups $H^1_c(M)$ and $H^1_c(M^\vee)$ are finite free, the cup product pairing $H^1_c(\mathbb A^1, M) \otimes H^1_c(\mathbb A^1, M^\vee) \to \Lambda(-1)$ (`cupAbs`) is perfect (`bijective_cPair_cupAbs`). It builds on the étale sheaf, compact support, proper base change, Künneth, Frobenius structure and relative cup pairing libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtPBCB_*`, `RPLib_FX_EtPBCC1_*` ... `RPLib_FX_EtPBCC4_*`, `RPLib_FX_EtArithA_*`, `RPLib_FX_Lisse2D_*`, `RPLib_FX_AuxSheaf_*`, `RPLib_FX_FourB_*`, `RPLib_FX_EtCupA_*`). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   P. Deligne, Cohomologie à supports propres, SGA 4, Exposé XVII; P. Deligne, La formule de dualité globale, SGA 4, Exposé XVIII; P. Deligne, La conjecture de Weil II, Publ. Math. IHES 52 (1980); N. M. Katz, Gauss Sums, Kloosterman Sums, and Monodromy Groups, Annals of Math. Studies 116 (1988)

import Mathlib
import Definitions.hex_b1.hex_9e.Def_RPLib_FX_AuxSheaf_012

/-!
# Duality for the cup pairing on the affine line, library file 009

Declarations of the formalization of the perfectness of the cup product pairing
H^1_c(A^1, M) tensor H^1_c(A^1, M^dual) -> Lambda(-1) for a lisse sheaf M on the affine line that is totally
wild at infinity (bijective_cPair_cupAbs), and of its relative form on A^1 x S (a4map, isIso_a4map): extension
by zero and retraction arguments, the diagonal restriction, Kuenneth and Leray comparisons and the trace,
re-hosted declaration by declaration from the library modules below, on top of the étale sheaf, compact
support, proper base change, Kuenneth, Frobenius structure and cup pairing libraries RPLib_FX_EtPBC*,
RPLib_FX_EtArith*, RPLib_FX_Lisse2D_*, RPLib_FX_FourB_* and RPLib_FX_EtCupA_*. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_EtH2C_Io1`: S4-EtH2-C (S, part 2): `ι_M : M ≃ T(M)` for a right exact `Λ`-linear functor `T` with `T(Λ) ≃ Λ`
* `S4.Def_RP_EtH2C_HcFn`: S4-EtH2-C (S, part 3a): cohomological functors on an abelian category, and constant sheaves
* `S4.Def_RP_EtH2C_Tm`: S4-EtH2-C phase T (Tm): the tame character of local data, and `G / G_1` is cyclic
* `S4.Def_RP_EtH2C_TmL`: S4-EtH2-C phase T (TmL): finite-level tame quotients are cyclic
* `S4.Def_RP_EtH2C_Fin1`: S4-EtH2-C (F7, generic part): cocycles on cyclic-by-`K` groups and on pro-(unit) subgroups
-/

set_option autoImplicit false

-- ===== S4.Def_RP_EtH2C_Io1 =====
section

/-!
# S4-EtH2-C (S, part 2): `ι_M : M ≃ T(M)` for a right exact `Λ`-linear functor `T` with `T(Λ) ≃ Λ`

`HcFun Λ` packages a `Λ`-linear functor `T` on `Λ`-modules (`map_id`, `map_comp`, `map_add`, `map_smul`) that is
onto along onto maps (`surj`) and exact in the middle at `ker g ↪ M ↠ N` (`exact`); the instance used is
`H²_c(A¹, -)` on constant sheaves (`Def_RP_EtH2C_HcFn`). For `t ∈ T(Λ)`, `iota t M m := T(1 ↦ m) t` is
`Λ`-linear and natural. If `t = tr⁻¹ 1` for `tr : T(Λ) ≃ₗ[Λ] Λ`, then `ι` is bijective on `Λ^ι` and, by
right exactness, on every finite `M` over a finite `Λ`: **`iotaEquiv`** `M ≃ₗ[Λ] T(M)` (Eilenberg-Watts).
Abstract on purpose: no sheaf cohomology types here, so the kernel checks stay cheap.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open CategoryTheory

noncomputable section

namespace RamanujanPetersson.EtH2C

/-- A `Λ`-linear functor on `Λ`-modules, onto along onto maps and exact at `ker g ↪ M ↠ N`. -/
structure HcFun (Λ : Type) [CommRing Λ] where
  /-- the value on objects -/
  obj : ModuleCat.{0} Λ → Type
  [acg : ∀ M, AddCommGroup (obj M)]
  [mod : ∀ M, Module Λ (obj M)]
  /-- the value on maps -/
  map : ∀ {M N : ModuleCat.{0} Λ}, (M ⟶ N) → obj M →ₗ[Λ] obj N
  map_id : ∀ (M : ModuleCat.{0} Λ) (x : obj M), map (𝟙 M) x = x
  map_comp : ∀ {M N P : ModuleCat.{0} Λ} (f : M ⟶ N) (g : N ⟶ P) (x : obj M), map (f ≫ g) x = map g (map f x)
  map_add : ∀ {M N : ModuleCat.{0} Λ} (f g : M ⟶ N) (x : obj M), map (f + g) x = map f x + map g x
  map_smul : ∀ {M N : ModuleCat.{0} Λ} (r : Λ) (f : M ⟶ N) (x : obj M), map (r • f) x = r • map f x
  surj : ∀ {M N : Type} [AddCommGroup M] [Module Λ M] [AddCommGroup N] [Module Λ N] (g : M →ₗ[Λ] N),
    Function.Surjective g → Function.Surjective (map (ModuleCat.ofHom g))
  exact : ∀ {M N : Type} [AddCommGroup M] [Module Λ M] [AddCommGroup N] [Module Λ N] (g : M →ₗ[Λ] N),
    Function.Surjective g → ∀ y : obj (ModuleCat.of Λ M), map (ModuleCat.ofHom g) y = 0 →
      ∃ z : obj (ModuleCat.of Λ (LinearMap.ker g)), map (ModuleCat.ofHom (LinearMap.ker g).subtype) z = y

attribute [instance] HcFun.acg HcFun.mod

namespace HcFun

variable {Λ : Type} [CommRing Λ] (T : HcFun Λ)

theorem map_zero' {M N : ModuleCat.{0} Λ} (x : T.obj M) : T.map (0 : M ⟶ N) x = 0 := by
  have h := T.map_add (0 : M ⟶ N) 0 x
  rw [add_zero] at h
  simpa using h

theorem map_sum {ι : Type} (s : Finset ι) {M N : ModuleCat.{0} Λ} (f : ι → (M ⟶ N)) (x : T.obj M) :
    T.map (∑ i ∈ s, f i) x = ∑ i ∈ s, T.map (f i) x := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.sum_empty, map_zero']
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, map_add, ih]

/-- **`ι_M(m) = T(1 ↦ m) t`.** -/
def iota (t : T.obj (ModuleCat.of Λ Λ)) (M : ModuleCat.{0} Λ) (m : M) : T.obj M :=
  T.map (ModuleCat.ofHom (LinearMap.toSpanSingleton Λ M m)) t

variable (t : T.obj (ModuleCat.of Λ Λ))

theorem iota_natural {M N : ModuleCat.{0} Λ} (g : M ⟶ N) (m : M) :
    T.map g (T.iota t M m) = T.iota t N (g.hom m) := by
  have h : ModuleCat.ofHom (LinearMap.toSpanSingleton Λ M m) ≫ g =
      ModuleCat.ofHom (LinearMap.toSpanSingleton Λ N (g.hom m)) := by
    ext
    simp
  rw [iota, iota, ← map_comp, h]

/-- `ι_M` as a `Λ`-linear map. -/
def iotaL (M : ModuleCat.{0} Λ) : M →ₗ[Λ] T.obj M where
  toFun := T.iota t M
  map_add' m m' := by
    have h : ModuleCat.ofHom (LinearMap.toSpanSingleton Λ M (m + m')) =
        ModuleCat.ofHom (LinearMap.toSpanSingleton Λ M m) + ModuleCat.ofHom (LinearMap.toSpanSingleton Λ M m') := by
      ext
      simp
    rw [iota, h, map_add]
    rfl
  map_smul' r m := by
    have h : ModuleCat.ofHom (LinearMap.toSpanSingleton Λ M (r • m)) =
        r • ModuleCat.ofHom (LinearMap.toSpanSingleton Λ M m) := by
      ext
      simp
    rw [iota, h, map_smul]
    rfl

theorem iotaL_apply (M : ModuleCat.{0} Λ) (m : M) : T.iotaL t M m = T.iota t M m := rfl

theorem iota_one_eq (r : Λ) : T.iota t (ModuleCat.of Λ Λ) r = r • t := by
  have h : ModuleCat.ofHom (LinearMap.toSpanSingleton Λ Λ r) = r • 𝟙 (ModuleCat.of Λ Λ) := by
    ext
    simp
  rw [iota, h, map_smul, map_id]

theorem eq_iota_tr (tr : T.obj (ModuleCat.of Λ Λ) ≃ₗ[Λ] Λ) (z : T.obj (ModuleCat.of Λ Λ)) :
    z = T.iota (tr.symm 1) (ModuleCat.of Λ Λ) (tr z) := by
  rw [iota_one_eq, ← tr.symm.map_smul, smul_eq_mul, mul_one, tr.symm_apply_apply]

section Free

variable (ι : Type) [Fintype ι] [DecidableEq ι]

/-- The coordinate projections and inclusions of `Λ^ι`. -/
abbrev prj (i : ι) : ModuleCat.of Λ (ι → Λ) ⟶ ModuleCat.of Λ Λ := ModuleCat.ofHom (LinearMap.proj i)

abbrev sng (i : ι) : ModuleCat.of Λ Λ ⟶ ModuleCat.of Λ (ι → Λ) :=
  ModuleCat.ofHom (LinearMap.single Λ (fun _ : ι => Λ) i)

theorem sum_prj_sng : ∑ i, prj (Λ := Λ) ι i ≫ sng ι i = 𝟙 (ModuleCat.of Λ (ι → Λ)) := by
  refine ModuleCat.hom_ext (LinearMap.ext fun v => funext fun j => ?_)
  simp [Pi.single_apply]

theorem iota_surj_free (tr : T.obj (ModuleCat.of Λ Λ) ≃ₗ[Λ] Λ) (y : T.obj (ModuleCat.of Λ (ι → Λ))) :
    ∃ v, T.iota (tr.symm 1) (ModuleCat.of Λ (ι → Λ)) v = y := by
  have h1 : y = ∑ i, T.map (sng ι i) (T.map (prj ι i) y) := by
    conv_lhs => rw [← T.map_id _ y, ← sum_prj_sng, map_sum]
    exact Finset.sum_congr rfl fun i _ => T.map_comp _ _ y
  refine ⟨∑ i, Pi.single i (tr (T.map (prj ι i) y)), ?_⟩
  rw [← iotaL_apply, _root_.map_sum]
  conv_rhs => rw [h1]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [iotaL_apply]
  conv_rhs => rw [eq_iota_tr T tr (T.map (prj ι i) y), iota_natural]
  rfl

theorem iota_inj_free (tr : T.obj (ModuleCat.of Λ Λ) ≃ₗ[Λ] Λ) (v : ι → Λ)
    (hv : T.iota (tr.symm 1) (ModuleCat.of Λ (ι → Λ)) v = 0) : v = 0 := by
  funext i
  have h := congrArg (T.map (prj ι i)) hv
  rw [iota_natural, _root_.map_zero, iota_one_eq] at h
  have h2 := congrArg tr h
  rw [tr.map_smul, tr.apply_symm_apply, smul_eq_mul, mul_one, _root_.map_zero] at h2
  exact h2

end Free

variable (tr : T.obj (ModuleCat.of Λ Λ) ≃ₗ[Λ] Λ)

theorem iota_surj (M : ModuleCat.{0} Λ) [Module.Finite Λ M] (y : T.obj M) :
    ∃ m, T.iota (tr.symm 1) M m = y := by
  obtain ⟨n, π, hπ⟩ := Module.Finite.exists_fin' Λ M
  obtain ⟨y', rfl⟩ := T.surj π hπ y
  obtain ⟨v, rfl⟩ := T.iota_surj_free (Fin n) tr y'
  exact ⟨π v, (T.iota_natural (tr.symm 1) (ModuleCat.ofHom π) v).symm⟩

theorem iota_inj [Finite Λ] (M : ModuleCat.{0} Λ) [Module.Finite Λ M] (m : M)
    (hm : T.iota (tr.symm 1) M m = 0) : m = 0 := by
  obtain ⟨n, π, hπ⟩ := Module.Finite.exists_fin' Λ M
  obtain ⟨v, rfl⟩ := hπ m
  have h0 : T.map (ModuleCat.ofHom π) (T.iota (tr.symm 1) (ModuleCat.of Λ (Fin n → Λ)) v) = 0 := by
    rw [iota_natural]
    exact hm
  obtain ⟨z, hz⟩ := T.exact π hπ _ h0
  have : Module.Finite Λ (LinearMap.ker π) := Module.Finite.of_finite
  obtain ⟨w, rfl⟩ := T.iota_surj tr (ModuleCat.of Λ (LinearMap.ker π)) z
  rw [iota_natural] at hz
  have hz' : T.iota (tr.symm 1) (ModuleCat.of Λ (Fin n → Λ)) ((w : Fin n → Λ) - v) = 0 := by
    rw [← iotaL_apply, _root_.map_sub, iotaL_apply, iotaL_apply, sub_eq_zero]
    exact hz
  have hw := T.iota_inj_free (Fin n) tr _ hz'
  rw [sub_eq_zero] at hw
  rw [← hw]
  exact w.2

/-- **`ι_M : M ≃ₗ[Λ] T(M)`** for finite `M` (finite `Λ`). -/
def iotaEquiv [Finite Λ] (M : ModuleCat.{0} Λ) [Module.Finite Λ M] : M ≃ₗ[Λ] T.obj M :=
  LinearEquiv.ofBijective (T.iotaL (tr.symm 1) M)
    ⟨(injective_iff_map_eq_zero _).2 fun m hm => T.iota_inj tr M m hm, fun y => T.iota_surj tr M y⟩

theorem iotaEquiv_apply [Finite Λ] (M : ModuleCat.{0} Λ) [Module.Finite Λ M] (m : M) :
    T.iotaEquiv tr M m = T.iota (tr.symm 1) M m := rfl

end HcFun

end RamanujanPetersson.EtH2C

end

end

-- ===== S4.Def_RP_EtH2C_HcFn =====
section

/-!
# S4-EtH2-C (S, part 3a): cohomological functors on an abelian category, and constant sheaves

* `CohFun Λ C`: a `Λ`-linear functor `C → Mod_Λ` (on objects `obj`, on maps `map`) that is right exact on short
  exact sequences (`surj`, `exact`). Example: `H^n_c` with `H^{n+1}_c = 0` (`Def_RP_EtH2C_HcCo`).
* `CohFun.toHcFun T Φ`: `T ∘ Φ : Mod_Λ → Mod_Λ` is an `HcFun` for an exact `Λ`-linear `Φ`.
* The constant-sheaf functor is `Λ`-linear and exact; `cS k Λ` on `A¹_k`.
All proofs are abstract (no `H_c` types), which keeps kernel checking cheap.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits Abelian

noncomputable section

namespace RamanujanPetersson.EtH2C

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact
  RamanujanPetersson.EtLin

universe u v w

/-- A right exact `Λ`-linear "cohomology" functor `C → Mod_Λ`, unbundled. -/
structure CohFun (Λ : Type) [CommRing Λ] (C : Type w) [Category.{v} C] [Abelian C] [Linear Λ C] where
  /-- the value on objects -/
  obj : C → Type
  [acg : ∀ F, AddCommGroup (obj F)]
  [mod : ∀ F, Module Λ (obj F)]
  /-- the value on maps -/
  map : ∀ {F G : C}, (F ⟶ G) → obj F →ₗ[Λ] obj G
  map_id : ∀ (F : C) (x : obj F), map (𝟙 F) x = x
  map_comp : ∀ {F G H : C} (a : F ⟶ G) (b : G ⟶ H) (x : obj F), map (a ≫ b) x = map b (map a x)
  map_add : ∀ {F G : C} (a b : F ⟶ G) (x : obj F), map (a + b) x = map a x + map b x
  map_smul : ∀ {F G : C} (r : Λ) (a : F ⟶ G) (x : obj F), map (r • a) x = r • map a x
  surj : ∀ {S : ShortComplex C}, S.ShortExact → Function.Surjective (map S.g)
  exact : ∀ {S : ShortComplex C}, S.ShortExact → ∀ y : obj S.X₂, map S.g y = 0 → ∃ x : obj S.X₁, map S.f x = y

attribute [instance] CohFun.acg CohFun.mod

namespace CohFun

variable {Λ : Type} [CommRing Λ] {C : Type w} [Category.{v} C] [Abelian C] [Linear Λ C] (T : CohFun Λ C)

/-- **`T ∘ Φ`** for an exact `Λ`-linear `Φ : Mod_Λ ⥤ C` is an `HcFun`. -/
def toHcFun (Φ : ModuleCat.{0} Λ ⥤ C) [Φ.Additive] [Φ.Linear Λ] [PreservesFiniteLimits Φ]
    [PreservesFiniteColimits Φ] : HcFun Λ where
  obj M := T.obj (Φ.obj M)
  map g := T.map (Φ.map g)
  map_id M x := by rw [Φ.map_id]; exact T.map_id _ x
  map_comp f g x := by rw [Φ.map_comp]; exact T.map_comp _ _ x
  map_add f g x := by rw [Φ.map_add]; exact T.map_add _ _ x
  map_smul r f x := by rw [CategoryTheory.Functor.map_smul]; exact T.map_smul r _ x
  surj g hg := T.surj ((LinearMap.shortExact_shortComplexKer hg).map_of_exact Φ)
  exact g hg y hy := T.exact ((LinearMap.shortExact_shortComplexKer hg).map_of_exact Φ) y hy

theorem toHcFun_obj (Φ : ModuleCat.{0} Λ ⥤ C) [Φ.Additive] [Φ.Linear Λ] [PreservesFiniteLimits Φ]
    [PreservesFiniteColimits Φ] (M : ModuleCat.{0} Λ) : (T.toHcFun Φ).obj M = T.obj (Φ.obj M) := rfl

theorem toHcFun_map (Φ : ModuleCat.{0} Λ ⥤ C) [Φ.Additive] [Φ.Linear Λ] [PreservesFiniteLimits Φ]
    [PreservesFiniteColimits Φ] {M N : ModuleCat.{0} Λ} (g : M ⟶ N) (x : (T.toHcFun Φ).obj M) :
    (T.toHcFun Φ).map g x = T.map (Φ.map g) x := rfl

end CohFun

section Gen

end Gen

section A1

end A1

end RamanujanPetersson.EtH2C

end

end

-- ===== S4.Def_RP_EtH2C_Tm =====
section

/-!
# S4-EtH2-C phase T (Tm): the tame character of local data, and `G / G_1` is cyclic

Generic `Swan.LocData G L` (valuation `v`, uniformizer `ϖ`) with a field of constants `k → L` that approximates every
integral element mod `𝔭` (`hres`) and has nonnegative valuation (`hv0`):
* `uT σ = σ ϖ · ϖ⁻¹` (a unit), `tameC σ ∈ k` the constant with `v(uT σ - tameC σ) ≥ 1`;
* **`tameChar : G →* kˣ`** with **`ker_tameChar : ker = G_1`** (`G_1 = ramFn.lower 1`);
* **`isCyclic_quot_lower`**: `G ⧸ G_1` is cyclic (`[Finite G]`).
Group theory used by the inflation argument (phase T, INF):
* **`exists_pow_mul_mem`**: `D ⧸ W` cyclic, `χ : D ↠ ℤ/N` trivial on `W`, `χ d = 0` ⇒ `d = y ^ N * w`, `w ∈ W`;
* `cocycle_pow`: `c (y ^ n) = Σ_{i<n} ρ(y)^i (c y)`; `sum_range_mul_eq_zero`: geometric sums collapse.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RamanujanPetersson.EtH2C

open RamanujanPetersson.AbsWild

section Gen

variable {G L k : Type*} [Group G] [Field L] [MulSemiringAction G L] (D : Swan.LocData G L)
  [Field k] [Algebra k L]

/-- `u σ = σ ϖ · ϖ⁻¹`. -/
abbrev uT (σ : G) : L := σ • D.ϖ * D.ϖ⁻¹

theorem smul_ϖ_eq (σ : G) : σ • D.ϖ = uT D σ * D.ϖ := by
  rw [uT, inv_mul_cancel_right₀ D.ϖ_ne_zero]

theorem uT_mul (σ τ : G) : uT D (σ * τ) = σ • uT D τ * uT D σ := by
  have h1 : (σ * τ) • D.ϖ = σ • (uT D τ * D.ϖ) := by rw [mul_smul, smul_ϖ_eq]
  rw [uT, h1, smul_mul', smul_ϖ_eq D σ, mul_assoc, mul_assoc, mul_inv_cancel₀ D.ϖ_ne_zero, mul_one]

theorem uT_one : uT D (1 : G) = 1 := by
  rw [uT, one_smul, mul_inv_cancel₀ D.ϖ_ne_zero]

variable {D} in
theorem v_alg_eq_zero (hv0 : ∀ c : k, 0 ≤ D.v (algebraMap k L c)) {c : k} (hc : c ≠ 0) :
    D.v (algebraMap k L c) = 0 := by
  have hsum : D.v (algebraMap k L c) + D.v (algebraMap k L c⁻¹) = 0 := by
    rw [← AddValuation.map_mul, ← map_mul, mul_inv_cancel₀ hc, map_one, AddValuation.map_one]
  exact ((add_eq_zero_iff_of_nonneg (hv0 c) (hv0 c⁻¹)).1 hsum).1

theorem not_one_le_zero : ¬ ((1 : WithTop ℤ) ≤ 0) := by
  rw [← WithTop.coe_one, ← WithTop.coe_zero, WithTop.coe_le_coe]
  omega

theorem one_le_add_of {a b : WithTop ℤ} (ha : 1 ≤ a) (hb : 0 ≤ b) : 1 ≤ a + b :=
  le_trans (le_of_eq (add_zero 1).symm) (add_le_add ha hb)

variable {D} in
theorem const_eq_of_close (hv0 : ∀ c : k, 0 ≤ D.v (algebraMap k L c)) {c c' : k}
    (h : 1 ≤ D.v (algebraMap k L c - algebraMap k L c')) : c = c' := by
  by_contra hne
  have h0 := v_alg_eq_zero hv0 (sub_ne_zero.2 hne)
  have e : algebraMap k L c - algebraMap k L c' = algebraMap k L (c - c') := (map_sub _ _ _).symm
  rw [e, h0] at h
  exact not_one_le_zero h

variable (hres : ∀ x : L, 0 ≤ D.v x → ∃ c : k, 1 ≤ D.v (x - algebraMap k L c))

/-- The tame constant: `v(σ ϖ / ϖ - tameC σ) ≥ 1`. -/
def tameC (σ : G) : k := Classical.choose (hres (uT D σ) (v_unit_nonneg D σ))

theorem tameC_spec (σ : G) : 1 ≤ D.v (uT D σ - algebraMap k L (tameC D hres σ)) :=
  Classical.choose_spec (hres (uT D σ) (v_unit_nonneg D σ))

theorem tameC_ne_zero (σ : G) : tameC D hres σ ≠ 0 := by
  intro h0
  have h := tameC_spec D hres σ
  rw [h0, map_zero, sub_zero] at h
  have h2 : D.v (σ • D.ϖ) = D.v (uT D σ) + 1 := by rw [smul_ϖ_eq D σ, D.v.map_mul, D.v_ϖ]
  rw [D.v_smul, D.v_ϖ] at h2
  have h3 : (1 : WithTop ℤ) + 1 ≤ 1 :=
    calc (1 : WithTop ℤ) + 1 ≤ D.v (uT D σ) + 1 := add_le_add h le_rfl
      _ = 1 := h2.symm
  rw [← WithTop.coe_one, ← WithTop.coe_add, WithTop.coe_le_coe] at h3
  omega

theorem mem_lower_one_iff (σ : G) : σ ∈ D.ramFn.lower 1 ↔ 1 ≤ D.v (uT D σ - 1) := by
  rw [Swan.RamFn.mem_lower, Swan.LocData.ramFn_i]
  have e : σ • D.ϖ - D.ϖ = (uT D σ - 1) * D.ϖ := by rw [sub_mul, one_mul, ← smul_ϖ_eq]
  rw [e, D.v.map_mul, D.v_ϖ]
  induction hx : D.v (uT D σ - 1) with
  | top =>
    rw [top_add, Swan.toENat_top]
    exact ⟨fun _ => le_top, fun _ => le_top⟩
  | coe m =>
    have e1 : ((m : WithTop ℤ) + 1) = ((m + 1 : ℤ) : WithTop ℤ) := by
      rw [WithTop.coe_add, WithTop.coe_one]
    have e2 : ((1 : WithTop ℤ) ≤ (m : WithTop ℤ)) ↔ 1 ≤ m := by
      rw [← WithTop.coe_one, WithTop.coe_le_coe]
    rw [e1, Swan.toENat_coe, e2, ENat.natCast_le_natCast]
    omega

variable (hv0 : ∀ c : k, 0 ≤ D.v (algebraMap k L c))

include hres hv0

theorem tameC_eq_of (σ : G) {c : k} (hc : 1 ≤ D.v (uT D σ - algebraMap k L c)) : tameC D hres σ = c := by
  apply const_eq_of_close hv0
  have e : algebraMap k L (tameC D hres σ) - algebraMap k L c =
      (uT D σ - algebraMap k L c) - (uT D σ - algebraMap k L (tameC D hres σ)) := by ring
  rw [e]
  exact le_trans (le_min hc (tameC_spec D hres σ)) (D.v.map_sub _ _)

theorem tameC_one : tameC D hres (1 : G) = 1 :=
  tameC_eq_of D hres hv0 1 (by rw [uT_one, map_one, sub_self, AddValuation.map_zero]; exact le_top)

theorem tameC_mul (σ τ : G) : tameC D hres (σ * τ) = tameC D hres σ * tameC D hres τ := by
  apply tameC_eq_of D hres hv0
  have hσ := tameC_spec D hres σ
  have hτ := tameC_spec D hres τ
  have hu0σ := v_unit_nonneg D σ
  have hu0τ := v_unit_nonneg D τ
  rw [uT_mul]
  have e : σ • uT D τ * uT D σ - algebraMap k L (tameC D hres σ * tameC D hres τ) =
      (σ • uT D τ - uT D τ) * uT D σ + (uT D τ - algebraMap k L (tameC D hres τ)) * uT D σ +
        (uT D σ - algebraMap k L (tameC D hres σ)) * algebraMap k L (tameC D hres τ) := by
    rw [map_mul]; ring
  rw [e]
  refine D.v.map_le_add (D.v.map_le_add ?_ ?_) ?_
  · rw [D.v.map_mul]; exact one_le_add_of (one_le_v_smul_sub D σ hu0τ) hu0σ
  · rw [D.v.map_mul]; exact one_le_add_of hτ hu0σ
  · rw [D.v.map_mul]; exact one_le_add_of hσ (hv0 _)

/-- **The tame character** `σ ↦ (σ ϖ / ϖ mod 𝔭) ∈ kˣ`. -/
def tameChar : G →* kˣ where
  toFun σ := Units.mk0 (tameC D hres σ) (tameC_ne_zero D hres σ)
  map_one' := Units.ext (tameC_one D hres hv0)
  map_mul' σ τ := Units.ext (tameC_mul D hres hv0 σ τ)

theorem tameChar_val (σ : G) : (tameChar D hres hv0 σ : k) = tameC D hres σ := rfl

theorem tameC_eq_one_iff (σ : G) : tameC D hres σ = 1 ↔ σ ∈ D.ramFn.lower 1 := by
  rw [mem_lower_one_iff]
  constructor
  · intro h
    have := tameC_spec D hres σ
    rwa [h, map_one] at this
  · intro h
    exact tameC_eq_of D hres hv0 σ (by rwa [map_one])

/-- **`ker (tameChar) = G_1`.** -/
theorem ker_tameChar : (tameChar D hres hv0).ker = D.ramFn.lower 1 := by
  ext σ
  rw [MonoidHom.mem_ker, ← tameC_eq_one_iff D hres hv0, ← Units.val_eq_one]
  rfl

/-- **`G ⧸ G_1` is cyclic.** -/
theorem isCyclic_quot_lower [Finite G] : IsCyclic (G ⧸ D.ramFn.lower 1) := by
  let e : G ⧸ D.ramFn.lower 1 ≃* G ⧸ (tameChar D hres hv0).ker :=
    QuotientGroup.quotientMulEquivOfEq (ker_tameChar D hres hv0).symm
  have hinj : Function.Injective
      ((Units.coeHom k).comp ((QuotientGroup.kerLift (tameChar D hres hv0)).comp e.toMonoidHom)) := by
    intro a b h
    exact e.injective (QuotientGroup.kerLift_injective _ (Units.ext h))
  exact isCyclic_of_injective_ringHom _ hinj

end Gen

section Grp

end Grp

end RamanujanPetersson.EtH2C

end

end

-- ===== S4.Def_RP_EtH2C_TmL =====
section

/-!
# S4-EtH2-C phase T (TmL): finite-level tame quotients are cyclic

At a finite Galois level `L` of the absolute picture (S4-AbsWild `locData k h0 hk L`), with the constants `k → A → L`:
* `hres_L`, `hv0_L`: residues are constants (from `res_QL`, `hk`) and constants have valuation `≥ 0`;
* **`isCyclic_inertia_quot`**: `inertia(Q_L) ⧸ G_1` is cyclic (tame character into `kˣ`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RamanujanPetersson.EtH2C

open RamanujanPetersson.AbsWild RamanujanPetersson.Swan IsDedekindDomain

variable {A K Ω : Type} [CommRing A] [IsDedekindDomain A] [Field K] [Algebra A K] [IsFractionRing A K]
  [Field Ω] [Algebra K Ω] [Algebra A Ω] [IsScalarTower A K Ω]
  (k : Type) [Field k] [IsAlgClosed k] [Algebra k A]
  {Q : Ideal (integralClosure A Ω)} [Q.IsPrime] (h0 : Q.comap (algebraMap A (integralClosure A Ω)) ≠ ⊥)
  (hk : ∀ a : A, ∃ c : k, a - algebraMap k A c ∈ Q.comap (algebraMap A (integralClosure A Ω)))
  (L : FiniteGaloisIntermediateField K Ω)

include h0 hk

theorem hv0_L : ∀ c : k, 0 ≤ (locData k h0 hk L).v (((algebraMap A L).comp (algebraMap k A)) c) := by
  intro c
  rw [locData_v]
  exact adicAdd_algebraMap_nonneg (QLh h0 L) (algebraMap A (integralClosure A L) (algebraMap k A c))

theorem hres_L : ∀ x : L, 0 ≤ (locData k h0 hk L).v x →
    ∃ c : k, 1 ≤ (locData k h0 hk L).v (x - ((algebraMap A L).comp (algebraMap k A)) c) := by
  intro x hx
  rw [locData_v] at hx ⊢
  obtain ⟨r, hr⟩ := exists_one_le_adicAdd_sub (QLh h0 L) hx
  obtain ⟨a, ha⟩ := res_QL k h0 hk L r
  obtain ⟨c, hc⟩ := hk a
  refine ⟨c, ?_⟩
  have h1 : algebraMap A (integralClosure A L) (a - algebraMap k A c) ∈ QL Q L := by
    rw [← Ideal.mem_comap, QL_under Q L]
    exact hc
  have hmem : r - algebraMap A (integralClosure A L) (algebraMap k A c) ∈ QL Q L := by
    have h2 := (QL Q L).add_mem ha h1
    rwa [map_sub, sub_add_sub_cancel] at h2
  have h3 : 1 ≤ adicAdd (QLh h0 L)
      (algebraMap (integralClosure A L) L (r - algebraMap A (integralClosure A L) (algebraMap k A c))) := by
    rw [one_le_adicAdd_algebraMap_iff, QLh_asIdeal]
    exact hmem
  have e : x - ((algebraMap A L).comp (algebraMap k A)) c = (x - algebraMap (integralClosure A L) L r) +
      algebraMap (integralClosure A L) L (r - algebraMap A (integralClosure A L) (algebraMap k A c)) := by
    rw [map_sub]
    have e2 : algebraMap (integralClosure A L) L (algebraMap A (integralClosure A L) (algebraMap k A c)) =
        ((algebraMap A L).comp (algebraMap k A)) c := rfl
    rw [e2]
    ring
  rw [e]
  exact le_trans (le_min hr h3) (AddValuation.map_add _ _ _)

/-- **`inertia(Q_L) ⧸ G_1` is cyclic.** -/
theorem isCyclic_inertia_quot :
    IsCyclic ((QL Q L).inertia (L ≃ₐ[K] L) ⧸ (locData k h0 hk L).ramFn.lower 1) := by
  letI : Algebra k L := ((algebraMap A L).comp (algebraMap k A)).toAlgebra
  exact isCyclic_quot_lower (locData k h0 hk L) (hres_L k h0 hk L) (hv0_L k h0 hk L)

end RamanujanPetersson.EtH2C

end

end

-- ===== S4.Def_RP_EtH2C_Fin1 =====
section

/-!
# S4-EtH2-C (F7, generic part): cocycles on cyclic-by-`K` groups and on pro-(unit) subgroups

* `zeroSub`: the zero set of a cocycle `c ∈ Z1 ρ I` is a subgroup of `I`;
* **`z1_eq_zero_of_gen`**: if `I ⧸ K` is generated by the class of `g`, a cocycle vanishing on `K` and at `g` is `0`;
* **`exists_cobdry_pro`**: (`G` profinite) a locally constant cocycle on `I` is a coboundary on every pro-(unit in `Λ`)
  subgroup `P ≤ I`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RamanujanPetersson.EtH2C

open RamanujanPetersson.EtCompact RamanujanPetersson.EtH2W RamanujanPetersson.CurveCoh

variable {Λ : Type} [CommRing Λ] {G : Type} [Group G] [TopologicalSpace G] {M : Type} [AddCommGroup M]
  [Module Λ M] (ρ : Representation Λ G M)

/-- The zero set of a cocycle is a subgroup. -/
def zeroSub (I : Subgroup G) {c : I → M} (hc : c ∈ Z1 ρ I) : Subgroup I where
  carrier := {x | c x = 0}
  one_mem' := Z1_one ρ I hc
  mul_mem' := fun {a b} ha hb => by
    have ha' : c a = 0 := ha
    have hb' : c b = 0 := hb
    show c (a * b) = 0
    rw [((mem_Z1 ρ I c).1 hc).2, ha', hb', map_zero, add_zero]
  inv_mem' := fun {a} ha => by
    have ha' : c a = 0 := ha
    show c a⁻¹ = 0
    have h := ((mem_Z1 ρ I c).1 hc).2 a a⁻¹
    rw [mul_inv_cancel, Z1_one ρ I hc, ha', zero_add] at h
    have h2 := congrArg (ρ ((a : G)⁻¹)) h
    rw [map_zero, ρ.inv_self_apply] at h2
    exact h2.symm

theorem mem_zeroSub (I : Subgroup G) {c : I → M} (hc : c ∈ Z1 ρ I) (x : I) :
    x ∈ zeroSub ρ I hc ↔ c x = 0 := Iff.rfl

/-- A cocycle vanishing on `K` and at a generator of `I ⧸ K` vanishes. -/
theorem z1_eq_zero_of_gen (I : Subgroup G) {c : I → M} (hc : c ∈ Z1 ρ I) (K : Subgroup I) [K.Normal] (g : I)
    (hg : ∀ x : I ⧸ K, x ∈ Subgroup.zpowers (QuotientGroup.mk g : I ⧸ K))
    (hK : ∀ x ∈ K, c x = 0) (hcg : c g = 0) (x : I) : c x = 0 := by
  obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.1 (hg (QuotientGroup.mk x))
  rw [← QuotientGroup.mk_zpow, QuotientGroup.eq] at hn
  have hZ : g ^ n ∈ zeroSub ρ I hc := (zeroSub ρ I hc).zpow_mem hcg n
  have hx : x = g ^ n * ((g ^ n)⁻¹ * x) := (mul_inv_cancel_left _ _).symm
  have h : x ∈ zeroSub ρ I hc := by
    rw [hx]
    exact (zeroSub ρ I hc).mul_mem hZ (hK _ hn)
  exact h

end RamanujanPetersson.EtH2C

end

end


