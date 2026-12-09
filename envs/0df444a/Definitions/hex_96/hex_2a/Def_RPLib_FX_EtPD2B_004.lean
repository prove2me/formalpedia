-- Prove2me | Definitions.hex_96.hex_2a.Def_RPLib_FX_EtPD2B_004
-- name    : RPLib_FX_EtPD2B_004
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-09T08:52:50.885418+00:00
-- url     : https://prove2.me/theorems/962a506a-2448-5472-8eb3-2ea70b9927c0
-- title:
--   H^4_c of the affine plane onto the coinvariants of the generic stalk, library file 004
-- statement:
--   File 004 of the library for the natural surjection from $H^4_c$ of the affine plane onto the coinvariants of the generic stalk: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtH2C_EpiC`: S4-EtH2-C (S, part 4a): a map from a lisse sheaf to a constant sheaf that is onto on the generic stalk is epi
--   * `S4.Def_RP_EtH2C_Io1`: S4-EtH2-C (S, part 2): `ι_M : M ≃ T(M)` for a right exact `Λ`-linear functor `T` with `T(Λ) ≃ Λ`
--   * `S4.Def_RP_EtOrth_Fib`: S4-EtOrth, part 4: fibrewise vanishing for `A^1_S ⟶ S`
--   * `S4.Def_RP_EtOrth_FibT`: S4-EtOrth, part 5: dimension bound and projection formula for `A^1_S ⟶ S`
--   * `S4.Def_RP_EtPD2_B_Van5`: S4-EtPD2-B, part 1b: `H^n_c(A^1 × Y, F) = 0` for `n > 4`
--   * `S4.Def_RP_EtPD2_B_Iso`: S4-EtPD2-B, part 3: `A² = A¹ ×_K (A¹ ×_K K) ≅ Spec K[x, y]`
--   * `S4.Def_RP_EtPD2_B_Qt`: S4-EtPD2-B, part 2: the canonical constant coinvariant quotient `q_G : G ↠ N_G` on `Spec A`
--   * `S4.Def_RP_EtH2C_HcEx`: S4-EtH2-C (S, part 1): `H^n_c(X, -)` on sheaf maps is an additive functor
--   * `S4.Def_RP_EtH2C_HcL`: S4-EtH2-C (S, part 3b): `hcMapU` is `Λ`-linear
--   * `S4.Def_RP_EtPD2_B_Surj`: S4-EtPD2-B, part 5a (P13-D2-SURJ): the canonical map `c_G : H⁴_c(A², G) → (G_η̄)_{π₁}`
--
--   **Formalization note.** One file of a library formalizing a natural surjection $c_G\colon H^4_c(\mathbb{A}^2_K, G) \twoheadrightarrow (G_{\bar\eta})_{\pi_1}$ for lisse étale sheaves $G$ of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`; `IsLisse`) on $\operatorname{Spec} K[x, y]$, $K$ algebraically closed, $\Lambda$ finite with $\ell^m \Lambda = 0$ and $\ell$ invertible in $K$: compact supports through $\mathbb{A}^2_K \subset (\mathbb{P}^1_K)^2$ ($H^n_c = \operatorname{Ext}^n(\Lambda_{(\mathbb{P}^1)^2}, j_! G)$), the vanishing of $H^5_c(\mathbb{A}^2_K, -)$ through the Leray sequence of the projection to $\mathbb{A}^1_K$, the canonical quotient of $G$ onto the constant sheaf on the coinvariants of the generic stalk, and the trace $H^4_c(\mathbb{A}^2_K, M) \cong M$. It builds on the published libraries `RPLib_FX_EtPBC*`, `RPLib_FX_EtP1*`, `RPLib_FX_EtLerayHcL_*`, `RPLib_FX_EtArithA_*` and `RPLib_FX_EtPD2A_*`. The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   M. Artin, A. Grothendieck, J.-L. Verdier, SGA 4, Exposé IX (constructible sheaves), Exposé X (cohomological dimension), Exposé XVII (cohomology with proper supports) and Exposé XVIII (the trace map), Lecture Notes in Math. 305, Springer (1973); P. Deligne, SGA 4 1/2, [Rapport]; N. Katz, Gauss Sums, Kloosterman Sums, and Monodromy Groups, Chapter 2

import Mathlib
import Definitions.hex_c9.hex_14.Def_RPLib_FX_EtPD2B_002
import Definitions.hex_d4.hex_75.Def_RPLib_FX_EtPD2B_003

/-!
# H^4_c of the affine plane onto the coinvariants of the generic stalk, library file 004

Declarations of the formalization of the natural surjection c_G : H^4_c(A^2_K, G) ->> (G_η̄)_{π₁} for lisse
étale sheaves G of Λ-modules on Spec K[x, y], K algebraically closed, Λ finite with l^m Λ = 0 and l
invertible in K: the isomorphism A^2 = A^1 ×_K (A^1 ×_K K) ≅ Spec K[x, y], the vanishing of H^5_c(A^2, -)
through the Leray sequence of the projection to A^1, the canonical quotient of G onto the constant sheaf
on the coinvariants, and the trace H^4_c(A^2, M) ≅ M, re-hosted declaration by declaration from the
library modules below, on top of the published étale sheaf, compact support, proper base change and
trace libraries RPLib_FX_EtPBC*, RPLib_FX_EtP1*, RPLib_FX_EtPBCC1..C4, RPLib_FX_EtLerayHcL_*,
RPLib_FX_EtArithA_* and RPLib_FX_EtPD2A_*. Each module contributes the declarations assigned to this
file, copied verbatim with the module's own `namespace` / `open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_EtH2C_EpiC`: S4-EtH2-C (S, part 4a): a map from a lisse sheaf to a constant sheaf that is onto on the generic stalk is epi
* `S4.Def_RP_EtH2C_Io1`: S4-EtH2-C (S, part 2): `ι_M : M ≃ T(M)` for a right exact `Λ`-linear functor `T` with `T(Λ) ≃ Λ`
* `S4.Def_RP_EtOrth_Fib`: S4-EtOrth, part 4: fibrewise vanishing for `A^1_S ⟶ S`
* `S4.Def_RP_EtOrth_FibT`: S4-EtOrth, part 5: dimension bound and projection formula for `A^1_S ⟶ S`
* `S4.Def_RP_EtPD2_B_Van5`: S4-EtPD2-B, part 1b: `H^n_c(A^1 × Y, F) = 0` for `n > 4`
* `S4.Def_RP_EtPD2_B_Iso`: S4-EtPD2-B, part 3: `A² = A¹ ×_K (A¹ ×_K K) ≅ Spec K[x, y]`
* `S4.Def_RP_EtPD2_B_Qt`: S4-EtPD2-B, part 2: the canonical constant coinvariant quotient `q_G : G ↠ N_G` on `Spec A`
* `S4.Def_RP_EtH2C_HcEx`: S4-EtH2-C (S, part 1): `H^n_c(X, -)` on sheaf maps is an additive functor
* `S4.Def_RP_EtH2C_HcL`: S4-EtH2-C (S, part 3b): `hcMapU` is `Λ`-linear
* `S4.Def_RP_EtPD2_B_Surj`: S4-EtPD2-B, part 5a (P13-D2-SURJ): the canonical map `c_G : H⁴_c(A², G) → (G_η̄)_{π₁}`
-/

set_option autoImplicit false

-- ===== S4.Def_RP_EtH2C_EpiC =====
section

/-!
# S4-EtH2-C (S, part 4a): a map from a lisse sheaf to a constant sheaf that is onto on the generic stalk is epi

`epi_toConst`: for `F` lisse on `Spec A` and `φ : F ⟶ N_X` (constant, `N` finite) with `φ_η̄` onto, `φ` is an
epimorphism (`F ≅ F_V` and `N_X ≅ F_{triv}` over one Galois cover, `FV_full`, `epi_FVMap_of_surjective`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits

noncomputable section

namespace RamanujanPetersson.EtH2C

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtSheaves.TorSec RamanujanPetersson.EtCompact
  RamanujanPetersson.EtArtinVan.Lisse GenBr

attribute [local instance] GalCover.ring GalCover.dom GalCover.alg GalCover.inj GalCover.fin GalCover.grp GalCover.fG GalCover.act GalCover.gal

variable (A K : Type) [CommRing A] [IsDomain A] [Field K] [Algebra A K] [IsFractionRing A K]
  [IsIntegrallyClosed A] [IsNoetherianRing A] {Λ : Type} [CommRing Λ]

include K in
/-- **A map from a lisse sheaf to a finite constant sheaf, onto on the generic stalk, is an epimorphism.** -/
theorem epi_toConst {F : EtSh Λ (Spec (CommRingCat.of A))} (hF : IsLisse Λ F) (N : ModuleCat.{0} Λ)
    [Module.Finite Λ N] (φ : F ⟶ constSh Λ (Spec (CommRingCat.of A)) N)
    (hs : Function.Surjective (((geomPtAt (genPt A)).stalkF Λ).map φ).hom) : Epi φ := by
  obtain ⟨L, hL, ρ, -, ⟨E1⟩⟩ := EssSurj.essSurj A K F hF
  have : Module.Finite Λ (stalk Λ F (genPt A)) := hF.finite_stalkF _
  obtain ⟨E2⟩ := nonempty_const_iso_FV A K L hL N
  have hψ : Function.Surjective (((geomPtAt (genPt A)).stalkF Λ).map (E1.inv ≫ φ ≫ E2.hom)).hom := by
    rw [Functor.map_comp, Functor.map_comp, ModuleCat.hom_comp, ModuleCat.hom_comp, LinearMap.coe_comp,
      LinearMap.coe_comp]
    exact ((iso_hom_surj (((geomPtAt (genPt A)).stalkF Λ).mapIso E2)).comp hs).comp
      (iso_hom_surj (((geomPtAt (genPt A)).stalkF Λ).mapIso E1.symm))
  have hepi := epi_FVMap_of_surjective Λ ρ _ _ (genMap_equivariant A K L hL Λ ρ _ (E1.inv ≫ φ ≫ E2.hom))
    (genMap_surjective_of_stalk A K L hL ρ _ _ hψ)
  rw [FV_full] at hepi
  have hq : φ = E1.hom ≫ (E1.inv ≫ φ ≫ E2.hom) ≫ E2.inv := by
    simp only [Category.assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id, Category.comp_id]
  rw [hq]
  infer_instance

end RamanujanPetersson.EtH2C

end

end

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

namespace HcFun

variable {Λ : Type} [CommRing Λ] (T : HcFun Λ)

variable (t : T.obj (ModuleCat.of Λ Λ))

section Free

variable (ι : Type) [Fintype ι] [DecidableEq ι]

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

-- ===== S4.Def_RP_EtOrth_Fib =====
section

/-!
# S4-EtOrth, part 4: fibrewise vanishing for `A^1_S ⟶ S`

`S` noetherian, locally of finite type over `K` (algebraically closed), `A^1_S = A^1_K ×_K S` with the
compactification `A1.cptOver K gS`.
* `fibSec K gS s : A^1_K ⟶ A^1_S`, the fibre at a `K`-rational geometric point `s` (through `fibA1Iso`);
  `fibSec_fst : fibSec ≫ pr_1 = 𝟙`, `fibSec_snd : fibSec ≫ pr_2 = (_ ⟶ Spec Ω) ≫ s.pt`;
* **`isZero_rshriek_A1_of_fib`**: if `H^q_c(A^1_K, fibSec^* F) = 0` at every `K`-rational `s`, then `R^q pr_! F = 0`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits

noncomputable section

namespace RamanujanPetersson.EtOrth

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtPBC RamanujanPetersson.EtCompact
  RamanujanPetersson.EtPBC.C2

section Sec

end Sec

section Van

variable (K : Type) [Field K] [IsAlgClosed K] (Λ : Type) [CommRing Λ] [IsNoetherianRing Λ] [Finite Λ]
  (p : ℕ) [ExpChar K p] [PerfectRing K p] (l : ℕ) [Fact l.Prime] (hl : (l : K) ≠ 0) (m : ℕ)
  (hΛ : ∀ x : Λ, (l ^ m) • x = 0) {S : Scheme.{0}} [IsNoetherian S] (gS : S ⟶ Spec (CommRingCat.of K))
  [LocallyOfFiniteType gS]

include p l hl m hΛ in
/-- **Fibrewise vanishing**: if `H^q_c(A^1_K, fibSec^* F) = 0` at every `K`-rational geometric point, then
`R^q pr_! F = 0` for `pr : A^1_S ⟶ S`. -/
theorem isZero_rshriek_A1_of_fib (F : EtSh Λ (pullback (A1.toSpecK K) gS)) (q : ℕ)
    (h : ∀ (s : GeomPt S) [IsIso (s.pt ≫ gS)],
      Subsingleton ((A1.cpt K).Hc Λ Set.univ ((pull (fibSec K gS s) Λ).obj F) q)) :
    IsZero (((A1.cptOver K gS).Rshriek Λ q).obj F) := by
  refine isZero_of_closed gS _ fun x hx => ?_
  show IsZero (stalk Λ _ x)
  have := isIso_geomPtAt gS x hx
  obtain ⟨e⟩ := rshriek_stalk_A1 K Λ p l hl m hΛ gS (geomPtAt x) F q
  have h1 := subsingleton_fib_of_sec K Λ gS (geomPtAt x) F q (h (geomPtAt x))
  exact ModuleCat.isZero_iff_subsingleton.2 ⟨fun a b => e.injective (Subsingleton.elim _ _)⟩

end Van

end RamanujanPetersson.EtOrth

end

end

-- ===== S4.Def_RP_EtOrth_FibT =====
section

/-!
# S4-EtOrth, part 5: dimension bound and projection formula for `A^1_S ⟶ S`

* **`isZero_rshriek_A1_add_three`**: `R^(n+3) pr_! F = 0` for every `F` (fibres are `A^1_K`);
* **`isZero_rshriek_A1_tens`**: if `R^q pr_! L = 0` and `M` has free stalks of positive finite rank at the closed
  points of `S`, then `R^q pr_! (L ⊗ pr^* M) = 0` (S4-EtPBC-C2 `proj_stalk_free`).
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory

noncomputable section

namespace RamanujanPetersson.EtOrth

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtPBC RamanujanPetersson.EtCompact
  RamanujanPetersson.EtPBC.C2

variable (K : Type) [Field K] [IsAlgClosed K] (Λ : Type) [CommRing Λ] [IsNoetherianRing Λ] [Finite Λ]
  (p : ℕ) [ExpChar K p] [PerfectRing K p] (l : ℕ) [Fact l.Prime] (hl : (l : K) ≠ 0) (m : ℕ)
  (hΛ : ∀ x : Λ, (l ^ m) • x = 0) {S : Scheme.{0}} [IsNoetherian S] (gS : S ⟶ Spec (CommRingCat.of K))
  [LocallyOfFiniteType gS]

include p l hl m hΛ in
/-- **Relative dimension one**: `R^(n+3) pr_! F = 0` for `pr : A^1_S ⟶ S`. -/
theorem isZero_rshriek_A1_add_three (F : EtSh Λ (pullback (A1.toSpecK K) gS)) (n : ℕ) :
    IsZero (((A1.cptOver K gS).Rshriek Λ (n + 3)).obj F) := by
  have hΛ' : ((l ^ m : ℕ) : Λ) = 0 := by simpa using hΛ 1
  refine isZero_rshriek_A1_of_fib K Λ p l hl m hΛ gS F (n + 3) fun s _ => ⟨fun a b => ?_⟩
  rw [CurveHn.A1.hc_add_three_eq_zero_all K l hl m hΛ' Set.univ _ n a,
    CurveHn.A1.hc_add_three_eq_zero_all K l hl m hΛ' Set.univ _ n b]

end RamanujanPetersson.EtOrth

end

end

-- ===== S4.Def_RP_EtPD2_B_Van5 =====
section

/-!
# S4-EtPD2-B, part 1b: `H^n_c(A^1 × Y, F) = 0` for `n > 4`

For `A^1 × Y ⊆ P^1 × Z_d` (`(A1.cpt K).prod d`, `d` any compactification of `Y` over `K = K̄`):
* `good_prZ`: PBC for `P^1 × Z_d ⟶ Z_d` at the closed points;
* **`hc_eq_zero_of_gt`**: `H^n_c(A^1 × Y, F) = 0` for `n > 4` when every sheaf on `P_d` has `H^q = 0` for `q > 2`
  (vanishing-range Leray, S4-EtArtinVan `H_eq_zero_of_range`, with `R^q pr_! = 0` for `q ≥ 3`).
The instances for `A^2 = An K 2` and `A^1 × A^1` are in `Def_RP_EtPD2_B_Van5A`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits

noncomputable section

namespace RamanujanPetersson.EtPD2B

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtPBC RamanujanPetersson.EtCompact
  RamanujanPetersson.EtLeray RamanujanPetersson.EtOrth RamanujanPetersson.EtArtinVan

variable (K : Type) [Field K] [IsAlgClosed K] (Λ : Type) [CommRing Λ] [IsNoetherianRing Λ] [Finite Λ]
  (p : ℕ) [ExpChar K p] [PerfectRing K p] (l : ℕ) [Fact l.Prime] (hl : (l : K) ≠ 0) (m : ℕ)
  (hΛ : ∀ x : Λ, (l ^ m) • x = 0)

section Gen

variable {Y : Scheme.{0}} [IsNoetherian Y] {gY : Y ⟶ Spec (CommRingCat.of K)} [LocallyOfFiniteType gY]
  (d : Cpt gY) [IsNoetherian d.Z] [LocallyOfFiniteType (d.i ≫ d.fbar)]

include p l hl m hΛ in
/-- **`H^n_c(A^1 × Y, F) = 0` for `n > 4`** when sheaves on `P_d` have no cohomology above degree `2`. -/
theorem hc_eq_zero_of_gt (hb : ∀ (M : EtSh Λ d.P) (q : ℕ), 2 < q → ∀ e : H Λ M q, e = 0)
    (F : EtSh Λ (pullback (A1.toSpecK K) gY)) (n : ℕ) (hn : 4 < n)
    (e : ((A1.cpt K).prod d).Hc Λ Set.univ F n) : e = 0 := by
  have h := H_eq_zero_of_range (prodPr (A1.cpt K) d) 2 hb 2 _ (fun q hq => ?_) n hn
    (hcUnivExtEquiv _ F n e)
  · exact (hcUnivExtEquiv _ F n).injective (h.trans (map_zero _).symm)
  · obtain ⟨q', rfl⟩ : ∃ q', q = q' + 3 := ⟨q - 3, by omega⟩
    exact IsZero.of_iso (Functor.map_isZero _ (isZero_rshriek_A1_add_three K Λ p l hl m hΛ gY F q'))
      (keyIso (A1.cpt K) d (d.i ≫ d.fbar) (fun x hx _ => good_prZ K Λ p l hl m hΛ d x hx) (q' + 3) F)

end Gen

end RamanujanPetersson.EtPD2B

end

end

-- ===== S4.Def_RP_EtPD2_B_Iso =====
section

/-!
# S4-EtPD2-B, part 3: `A² = A¹ ×_K (A¹ ×_K K) ≅ Spec K[x, y]`

S4-EtPBC-C2's tower model `An K 2` (where `An.cpt K 2`, hence `H^*_c(A², -)`, lives) against the ring model
`Spec K[x, y] = Spec (MvPolynomial (Fin 2) K)` (S4-EtFinite's `AnP K 2`, where lisse sheaves are given):
* **`a2AlgEquiv`**: `K[x, y] ≃ₐ[K] K[X] ⊗[K] K[X]`;
* **`a2Iso : An K 2 ≅ Spec K[x, y]`** (`pullback.map` with `A¹ ×_K K ≅ A¹`, then `pullbackSpecIso`).
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Polynomial
open scoped TensorProduct

noncomputable section

namespace RamanujanPetersson.EtPD2B

open RamanujanPetersson.EtCompact

variable (K : Type) [Field K]

/-- **`A² ≅ Spec K[x, y]`**: the tower model `An K 2` against the ring model. -/
def a2Iso : An K 2 ≅ Spec (CommRingCat.of (MvPolynomial (Fin 2) K)) :=
  asIso (a2Pb K) ≪≫ pullbackSpecIso K K[X] K[X] ≪≫
    Scheme.Spec.mapIso (a2AlgEquiv K).toRingEquiv.toCommRingCatIso.op

end RamanujanPetersson.EtPD2B

end

end

-- ===== S4.Def_RP_EtPD2_B_Qt =====
section

/-!
# S4-EtPD2-B, part 2: the canonical constant coinvariant quotient `q_G : G ↠ N_G` on `Spec A`

S4-EtH2-C's `qG` (`Def_RP_EtH2C_Qt`, `Def_RP_EtH2C_IsoN1`) for `A¹`, restated for any noetherian integrally closed
domain `A` (used for `A = K[x, y]`): for `G` lisse on `Spec A`, `N_G := (G_η̄)_{π₁}` (`coinvA`, coinvariants of
`EssSurj.fibRep`), `qA : G ⟶ N_G` (constant sheaf) with generic stalk map `G_η̄ ↠ N_G` (`qA_stalk`, `EssSurj.full`),
* **`epi_qA`**: `q_G` is an epimorphism (S4-EtH2-C `epi_toConst`);
* **`qA_natural`**: `q_G ≫ (φ_*)_X = φ ≫ q_{G'}` for `φ : G ⟶ G'` (`coinvMapA`, `stalk_faithful`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits

noncomputable section

namespace RamanujanPetersson.EtPD2B

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtSheaves.TorSec RamanujanPetersson.EtCompact
  RamanujanPetersson.EtArtinVan.Lisse GenBr RamanujanPetersson.EtH2C

attribute [local instance] GalCover.ring GalCover.dom GalCover.alg GalCover.inj GalCover.fin GalCover.grp GalCover.fG GalCover.act GalCover.gal

variable (A : Type) [CommRing A] [IsDomain A] [IsIntegrallyClosed A] [IsNoetherianRing A]

variable (FK : Type) [Field FK] [Algebra A FK] [IsFractionRing A FK] {Λ : Type} [CommRing Λ]

/-- **`q_G` is an epimorphism** (`epi_toConst`). -/
theorem epi_qA (G : EtSh Λ (Spec (CommRingCat.of A))) (hG : IsLisse Λ G) : Epi (qA A FK G hG) := by
  have := finite_coinvA A FK G hG
  refine epi_toConst A FK hG (coinvA A FK G hG) (qA A FK G hG) ?_
  rw [qA_stalk]
  exact qStalkA_surjective A FK G hG

end RamanujanPetersson.EtPD2B

end

end

-- ===== S4.Def_RP_EtH2C_HcEx =====
section

/-!
# S4-EtH2-C (S, part 1): `H^n_c(X, -)` on sheaf maps is an additive functor

For a compactification `c` and `hcMapU c a n : H^n_c(X, F) →+ H^n_c(X, G)` (S4-EtArith-A):
`hcMapU_id`, `hcMapU_comp`, `hcMapU_zero`, `hcMapU_add`, `hcMapU_sum`.
(The long exact sequence is in `Def_RP_EtH2C_HcLes`.)
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Abelian

noncomputable section

namespace RamanujanPetersson.EtH2C

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtArithA

universe u

variable {Λ : Type u} [CommRing Λ] {X B : Scheme.{u}} {f : X ⟶ B} (c : Cpt f)

theorem hcMapU_id (F : EtSh Λ X) (n : ℕ) (x : c.Hc Λ Set.univ F n) : hcMapU Λ c (𝟙 F) n x = x := by
  rw [hcMapU_apply, Category.id_comp, Iso.hom_inv_id, CategoryTheory.Functor.map_id]
  exact Ext.comp_mk₀_id x

theorem hcMapU_comp {F G H : EtSh Λ X} (a : F ⟶ G) (b : G ⟶ H) (n : ℕ) (x : c.Hc Λ Set.univ F n) :
    hcMapU Λ c (a ≫ b) n x = hcMapU Λ c b n (hcMapU Λ c a n x) := by
  rw [hcMapU_apply, hcMapU_apply, hcMapU_apply, ext_comp_mk₀_comp_mk₀, ← Functor.map_comp]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]

theorem hcMapU_add {F G : EtSh Λ X} (a b : F ⟶ G) (n : ℕ) (x : c.Hc Λ Set.univ F n) :
    hcMapU Λ c (a + b) n x = hcMapU Λ c a n x + hcMapU Λ c b n x := by
  rw [hcMapU_apply, hcMapU_apply, hcMapU_apply, Preadditive.add_comp, Preadditive.comp_add,
    Functor.map_add, Ext.mk₀_add, Ext.comp_add]

end RamanujanPetersson.EtH2C

end

end

-- ===== S4.Def_RP_EtH2C_HcL =====
section

/-!
# S4-EtH2-C (S, part 3b): `hcMapU` is `Λ`-linear

`hcMapU_smul'` and the bundled `hcMapUL c a n : H^n_c(X, F) →ₗ[Λ] H^n_c(X, G)`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits Abelian

noncomputable section

namespace RamanujanPetersson.EtH2C

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtArithA
  RamanujanPetersson.EtLin

universe u

section Smul

variable {Λ : Type u} [CommRing Λ] {X B : Scheme.{u}} {f : X ⟶ B} (c : Cpt f)

theorem hcMapU_smul' {F G : EtSh Λ X} (a : F ⟶ G) (r : Λ) (n : ℕ) (x : c.Hc Λ Set.univ F n) :
    hcMapU Λ c (r • a) n x = r • hcMapU Λ c a n x := by
  rw [hcMapU_apply, hcMapU_apply, Linear.smul_comp, Linear.comp_smul,
    CategoryTheory.Functor.map_smul, Ext.mk₀_smul, Ext.comp_smul]

end Smul

end RamanujanPetersson.EtH2C

end

end

-- ===== S4.Def_RP_EtPD2_B_Surj =====
section

/-!
# S4-EtPD2-B, part 5a (P13-D2-SURJ): the canonical map `c_G : H⁴_c(A², G) → (G_η̄)_{π₁}`

For `G` lisse on `Spec K[x, y]`, pulled back to the tower model `A² = An K 2` along `a2Iso`:
* `qA2`: `a2Iso^* q_G : a2Iso^* G ↠ (N_G)_{A²}` (`epi_qA2`, `qA2_natural`; `pullConst_natural`);
* `hcMapU_qA2_surjective`: `H⁴_c(A², qA2)` is onto (right exactness of `H⁴_c`, as `H⁵_c(A², -) = 0`);
* **`cA2`**: `H⁴_c(A², a2Iso^* G) →ₗ[Λ] N_G = (G_η̄)_{π₁}`, `H⁴_c(A², qA2)` followed by `hc4Equiv` and the
  Eilenberg-Watts identification `HcFun.iotaEquiv` (trace `trA2`).
`cA2_surjective` is in `Def_RP_EtPD2_B_SurjP`, `cA2_natural` in `Def_RP_EtPD2_B_Nat`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits

noncomputable section

namespace RamanujanPetersson.EtPD2B

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtH2C
  RamanujanPetersson.EtArithA RamanujanPetersson.EtArtinVan.Lisse

variable (K : Type) [Field K] [IsAlgClosed K] (Λ : Type) [CommRing Λ] [IsNoetherianRing Λ] [Finite Λ]
  (p : ℕ) [ExpChar K p] [PerfectRing K p] (l : ℕ) [Fact l.Prime] (hl : (l : K) ≠ 0) (m : ℕ)
  (hΛ : ∀ x : Λ, (l ^ m) • x = 0)
  (FK : Type) [Field FK] [Algebra (MvPolynomial (Fin 2) K) FK] [IsFractionRing (MvPolynomial (Fin 2) K) FK]

/-- **`q_G` on the tower model**: `a2Iso^* G ⟶ a2Iso^* (N_G) ≅ (N_G)_{A²}`. -/
def qA2 (G : EtSh Λ (Spec (CommRingCat.of (MvPolynomial (Fin 2) K)))) (hG : IsLisse Λ G) :
    (pull (a2Iso K).hom Λ).obj G ⟶ (cS2 K Λ).obj (coinvA (MvPolynomial (Fin 2) K) FK G hG) :=
  (pull (a2Iso K).hom Λ).map (qA (MvPolynomial (Fin 2) K) FK G hG) ≫
    (pullConst Λ (a2Iso K).hom (coinvA (MvPolynomial (Fin 2) K) FK G hG)).hom

/-- **`a2Iso^* q_G` is natural in `G`.** -/
theorem qA2_natural {G G' : EtSh Λ (Spec (CommRingCat.of (MvPolynomial (Fin 2) K)))} (hG : IsLisse Λ G)
    (hG' : IsLisse Λ G') (φ : G ⟶ G') :
    (pull (a2Iso K).hom Λ).map φ ≫ qA2 K Λ FK G' hG' =
      qA2 K Λ FK G hG ≫ (cS2 K Λ).map (coinvMapA (MvPolynomial (Fin 2) K) FK hG hG' φ) := by
  unfold qA2
  rw [← Category.assoc, ← Functor.map_comp, ← qA_natural, Functor.map_comp]
  simp only [Category.assoc]
  rw [pullConst_natural]

end RamanujanPetersson.EtPD2B

end

end


