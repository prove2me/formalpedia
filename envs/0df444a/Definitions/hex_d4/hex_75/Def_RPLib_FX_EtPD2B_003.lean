-- Prove2me | Definitions.hex_d4.hex_75.Def_RPLib_FX_EtPD2B_003
-- name    : RPLib_FX_EtPD2B_003
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-09T08:49:44.212772+00:00
-- url     : https://prove2.me/theorems/d475c2c1-52e1-5507-8b34-e0df43e78dd4
-- title:
--   H^4_c of the affine plane onto the coinvariants of the generic stalk, library file 003
-- statement:
--   File 003 of the library for the natural surjection from $H^4_c$ of the affine plane onto the coinvariants of the generic stalk: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtCompact_HcBd`: S4-EtCompact, E5 (O7): the dimension bound `H^i_c = 0` for `i > 2 dim` for curves in `P¹`
--   * `S4.Def_RP_EtH2C_Io1`: S4-EtH2-C (S, part 2): `ι_M : M ≃ T(M)` for a right exact `Λ`-linear functor `T` with `T(Λ) ≃ Λ`
--   * `S4.Def_RP_EtH2C_HcFn`: S4-EtH2-C (S, part 3a): cohomological functors on an abelian category, and constant sheaves
--   * `S4.Def_RP_EtH2C_HcLes`: S4-EtH2-C (S, part 1b): the long exact sequence of `H^n_c(X, -)` on sheaf maps
--
--   **Formalization note.** One file of a library formalizing a natural surjection $c_G\colon H^4_c(\mathbb{A}^2_K, G) \twoheadrightarrow (G_{\bar\eta})_{\pi_1}$ for lisse étale sheaves $G$ of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`; `IsLisse`) on $\operatorname{Spec} K[x, y]$, $K$ algebraically closed, $\Lambda$ finite with $\ell^m \Lambda = 0$ and $\ell$ invertible in $K$: compact supports through $\mathbb{A}^2_K \subset (\mathbb{P}^1_K)^2$ ($H^n_c = \operatorname{Ext}^n(\Lambda_{(\mathbb{P}^1)^2}, j_! G)$), the vanishing of $H^5_c(\mathbb{A}^2_K, -)$ through the Leray sequence of the projection to $\mathbb{A}^1_K$, the canonical quotient of $G$ onto the constant sheaf on the coinvariants of the generic stalk, and the trace $H^4_c(\mathbb{A}^2_K, M) \cong M$. It builds on the published libraries `RPLib_FX_EtPBC*`, `RPLib_FX_EtP1*`, `RPLib_FX_EtLerayHcL_*`, `RPLib_FX_EtArithA_*` and `RPLib_FX_EtPD2A_*`. The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   M. Artin, A. Grothendieck, J.-L. Verdier, SGA 4, Exposé IX (constructible sheaves), Exposé X (cohomological dimension), Exposé XVII (cohomology with proper supports) and Exposé XVIII (the trace map), Lecture Notes in Math. 305, Springer (1973); P. Deligne, SGA 4 1/2, [Rapport]; N. Katz, Gauss Sums, Kloosterman Sums, and Monodromy Groups, Chapter 2

import Mathlib
import Definitions.hex_d8.hex_75.Def_RPLib_FX_EtPD2B_001

/-!
# H^4_c of the affine plane onto the coinvariants of the generic stalk, library file 003

Declarations of the formalization of the natural surjection c_G : H^4_c(A^2_K, G) ->> (G_η̄)_{π₁} for lisse
étale sheaves G of Λ-modules on Spec K[x, y], K algebraically closed, Λ finite with l^m Λ = 0 and l
invertible in K: the isomorphism A^2 = A^1 ×_K (A^1 ×_K K) ≅ Spec K[x, y], the vanishing of H^5_c(A^2, -)
through the Leray sequence of the projection to A^1, the canonical quotient of G onto the constant sheaf
on the coinvariants, and the trace H^4_c(A^2, M) ≅ M, re-hosted declaration by declaration from the
library modules below, on top of the published étale sheaf, compact support, proper base change and
trace libraries RPLib_FX_EtPBC*, RPLib_FX_EtP1*, RPLib_FX_EtPBCC1..C4, RPLib_FX_EtLerayHcL_*,
RPLib_FX_EtArithA_* and RPLib_FX_EtPD2A_*. Each module contributes the declarations assigned to this
file, copied verbatim with the module's own `namespace` / `open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_EtCompact_HcBd`: S4-EtCompact, E5 (O7): the dimension bound `H^i_c = 0` for `i > 2 dim` for curves in `P¹`
* `S4.Def_RP_EtH2C_Io1`: S4-EtH2-C (S, part 2): `ι_M : M ≃ T(M)` for a right exact `Λ`-linear functor `T` with `T(Λ) ≃ Λ`
* `S4.Def_RP_EtH2C_HcFn`: S4-EtH2-C (S, part 3a): cohomological functors on an abelian category, and constant sheaves
* `S4.Def_RP_EtH2C_HcLes`: S4-EtH2-C (S, part 1b): the long exact sequence of `H^n_c(X, -)` on sheaf maps
-/

set_option autoImplicit false

-- ===== S4.Def_RP_EtCompact_HcBd =====
section

/-!
# S4-EtCompact, E5 (O7): the dimension bound `H^i_c = 0` for `i > 2 dim` for curves in `P¹`

* `StkTr.isIso_residueFieldMap`: maps surjective on stalks (closed immersions) induce isomorphisms of residue fields;
  `StkTr.mapPtIso'`, **`StkTr.isZero_push_closed`**: `(i_* G)_(i t) = 0` when `G_t = 0` (`i` a closed immersion);
* `hc_genStalk`: the generic stalk of `ι_* i_* j_! F_S` vanishes when no point of `S` lies over the generic point;
* **`Cpt.hc_add_three_eq_zero_P1`**: `H^(n+3)_c(S, F) = 0` for every compactification `c` whose ambient embeds into
  `P¹` by a closed immersion, every `S` and every `F` (`dim ≤ 1`);
* **`Cpt.hc_succ_eq_zero_P1`**: `H^(n+1)_c(S, F) = 0` when no point of `S` lies over the generic point of `P¹`
  (`dim S = 0`);
* `A1.hc_add_three_eq_zero_all`: the case `A¹ ⊆ P¹`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits Opposite Polynomial

noncomputable section

namespace RamanujanPetersson.EtCompact.StkTr

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact

universe u

end RamanujanPetersson.EtCompact.StkTr

namespace RamanujanPetersson.EtCompact.CurveHn

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact

variable (k : Type) [Field k] [IsAlgClosed k] {Λ : Type} [CommRing Λ]

variable (l : ℕ) [Fact l.Prime] (hl : (l : k) ≠ 0) (m : ℕ) (hΛ : ((l ^ m : ℕ) : Λ) = 0)

include hl hΛ

/-- **`H^(n+3)_c(S, F) = 0`** on `A¹` for every `S` and every `F`. -/
theorem A1.hc_add_three_eq_zero_all (S : Set (A1 k)) (F : EtSh Λ (A1 k)) (n : ℕ) (e : (A1.cpt k).Hc Λ S F (n + 3)) :
    e = 0 :=
  have : IsClosedImmersion (show (A1.cpt k).P ⟶ P1 k from 𝟙 (P1 k)) := (inferInstance : IsClosedImmersion (𝟙 (P1 k)))
  Cpt.hc_add_three_eq_zero_P1 k l hl m hΛ (A1.cpt k) (show (A1.cpt k).P ⟶ P1 k from 𝟙 (P1 k)) S F n e

end RamanujanPetersson.EtCompact.CurveHn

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

end Free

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

-- ===== S4.Def_RP_EtH2C_HcLes =====
section

/-!
# S4-EtH2-C (S, part 1b): the long exact sequence of `H^n_c(X, -)` on sheaf maps

For `S` short exact: `hcMapU_exact₂` (`H^n_c(S.X₁) → H^n_c(S.X₂) → H^n_c(S.X₃)` is exact) and
`hcMapU_surjective` (`H^n_c(S.X₂) → H^n_c(S.X₃)` is onto when `H^{n+1}_c(S.X₁) = 0`).
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Abelian

noncomputable section

namespace RamanujanPetersson.EtH2C

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtArithA

universe u

variable {Λ : Type u} [CommRing Λ] {X B : Scheme.{u}} {f : X ⟶ B} (c : Cpt f)

/-- **Exactness in the middle.** -/
theorem hcMapU_exact₂ {S : ShortComplex (EtSh Λ X)} (hS : S.ShortExact) (n : ℕ)
    (y : c.Hc Λ Set.univ S.X₂ n) (hy : hcMapU Λ c S.g n y = 0) :
    ∃ x : c.Hc Λ Set.univ S.X₁ n, hcMapU Λ c S.f n x = y :=
  Ext.covariant_sequence_exact₂ _ (cutSC_shortExact c hS) y hy

/-- **Right exactness**: `H^n_c(S.X₂) → H^n_c(S.X₃)` is onto when `H^{n+1}_c(S.X₁) = 0`. -/
theorem hcMapU_surjective {S : ShortComplex (EtSh Λ X)} (hS : S.ShortExact) (n : ℕ)
    (h : ∀ e : c.Hc Λ Set.univ S.X₁ (n + 1), e = 0) : Function.Surjective (hcMapU Λ c S.g n) := fun z =>
  Ext.covariant_sequence_exact₃ _ (cutSC_shortExact c hS) z rfl (h _)

end RamanujanPetersson.EtH2C

end

end


