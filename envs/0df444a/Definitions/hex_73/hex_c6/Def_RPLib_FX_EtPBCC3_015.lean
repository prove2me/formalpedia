-- Prove2me | Definitions.hex_73.hex_c6.Def_RPLib_FX_EtPBCC3_015
-- name    : RPLib_FX_EtPBCC3_015
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-11-27T09:09:55.986497+00:00
-- url     : https://prove2.me/theorems/73c623f6-4093-4e1f-a343-c407108bbb0f
-- title:
--   Compactly supported étale cohomology of affine space with Tate twists, library file 015
-- statement:
--   File 015 of the library for compactly supported étale cohomology of affine space with Tate twists: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtCompact_P1Exc`: S4-EtCompact, part 28: excision on `P^1_K` at `∞` (O8a, file 2)
--   * `S4.Def_RP_EtCompact_CurveHn`: S4-EtCompact, A5: `H^(n+3) = 0` on `A¹`, `G_m` and `P¹` over an algebraically closed field (O8c, rest)
--   * `S4.Def_RP_EtCompact_An`: S4-EtCompact, part 16: affine spaces `A^n ⊆ (P^1)^n` (O6, explicit compactifications)
--   * `S4.Def_RP_EtPBC_C3_Tw`: S4-EtPBC-C3, part 1: the Tate twists `Λ(n)` (row TW; the single definition of the project)
--   * `S4.Def_RP_EtPBC_C3_LinA`: S4-EtPBC-C3, part 2: the Kummer step of the trace, `Λ`-linear
--   * `S4.Def_RP_EtPBC_C3_Tr`: S4-EtPBC-C3, part 5: `H^*_c(A^1_K, Λ(n))`, `Λ`-linearly in degree 2
--   * `S4.Def_RP_EtLin_PBC`: S4-EtLin, PBC: S4-EtPBC-C1's proper base change isomorphisms, `Λ`-linearly
--   * `S4.Def_RP_EtPBC_C3_Spk`: S4-EtPBC-C3, part 4a: fibres at a point with `s.pt` an isomorphism; sheaves on `Spec Ω` from stalks
--   * `S4.Def_RP_EtLeray_An`: S4-EtLeray, part 14: compact-support Leray for `A^(n+1) ⟶ A^n` (O4)
--   * `S4.Def_RP_EtPBC_C3_An1`: S4-EtPBC-C3, part 10: `A^1` as `An K 1`
--
--   **Formalization note.** One file of a library formalizing the étale cohomology with compact supports of affine space over an algebraically closed field $K$ with Tate-twisted coefficients: for $\Lambda$ a finite ring with $\ell^m \Lambda = 0$ ($\ell$ invertible in $K$) and $\Lambda(k)$ the constant sheaf $(\Lambda \otimes \mu_{\ell^m})^{\otimes k}$, $H^q_c(\mathbb{A}^{n+1}_K, \Lambda(k)) = 0$ for $q \ne 2n+2$ and $H^{2n+2}_c(\mathbb{A}^{n+1}_K, \Lambda(n+1)) \cong \Lambda$ $\Lambda$-linearly, via $R^q \mathrm{pr}_!$ of the relative affine line and induction on the dimension. It builds on the proper base change libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtPBCB_*`, `RPLib_FX_EtPBCC1_*`, `RPLib_FX_EtPBCC2_*`). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   SGA 4, Exposé XVII (P. Deligne, cohomologie à supports propres) and Exposé XVIII, 2.9 (P. Deligne, morphisme trace), Lecture Notes in Math. 305, Springer (1973); P. Deligne, SGA 4 1/2, [Arcata], Lecture Notes in Math. 569 (1977); J. S. Milne, Étale Cohomology, Princeton University Press (1980), Chapter VI

import Mathlib
import Definitions.hex_76.hex_c5.Def_RPLib_FX_EtPBCC3_011
import Definitions.hex_29.hex_65.Def_RPLib_FX_EtPBCC3_012
import Definitions.hex_7a.hex_ce.Def_RPLib_FX_EtPBCC3_013
import Definitions.hex_ad.hex_4e.Def_RPLib_FX_EtPBCC3_014

/-!
# Compactly supported étale cohomology of affine space with Tate twists, library file 015

Declarations of the formalization of compactly supported étale cohomology of affine space over an
algebraically closed field with Tate-twisted coefficients: H^q_c(A^(n+1), Λ(k)) = 0 for q ≠ 2n+2 and
H^(2n+2)_c(A^(n+1), Λ(n+1)) ≃ Λ, Λ-linearly, re-hosted declaration by declaration from the library
modules below, on top of the proper base change libraries RPLib_FX_EtPBC, RPLib_FX_EtPBCB,
RPLib_FX_EtPBCC1 and RPLib_FX_EtPBCC2. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_EtCompact_P1Exc`: S4-EtCompact, part 28: excision on `P^1_K` at `∞` (O8a, file 2)
* `S4.Def_RP_EtCompact_CurveHn`: S4-EtCompact, A5: `H^(n+3) = 0` on `A¹`, `G_m` and `P¹` over an algebraically closed field (O8c, rest)
* `S4.Def_RP_EtCompact_An`: S4-EtCompact, part 16: affine spaces `A^n ⊆ (P^1)^n` (O6, explicit compactifications)
* `S4.Def_RP_EtPBC_C3_Tw`: S4-EtPBC-C3, part 1: the Tate twists `Λ(n)` (row TW; the single definition of the project)
* `S4.Def_RP_EtPBC_C3_LinA`: S4-EtPBC-C3, part 2: the Kummer step of the trace, `Λ`-linear
* `S4.Def_RP_EtPBC_C3_Tr`: S4-EtPBC-C3, part 5: `H^*_c(A^1_K, Λ(n))`, `Λ`-linearly in degree 2
* `S4.Def_RP_EtLin_PBC`: S4-EtLin, PBC: S4-EtPBC-C1's proper base change isomorphisms, `Λ`-linearly
* `S4.Def_RP_EtPBC_C3_Spk`: S4-EtPBC-C3, part 4a: fibres at a point with `s.pt` an isomorphism; sheaves on `Spec Ω` from stalks
* `S4.Def_RP_EtLeray_An`: S4-EtLeray, part 14: compact-support Leray for `A^(n+1) ⟶ A^n` (O4)
* `S4.Def_RP_EtPBC_C3_An1`: S4-EtPBC-C3, part 10: `A^1` as `An K 1`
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

section Closed

end Closed

end General

section Point

variable {Y : Scheme.{u}} (y : Y)

variable (Λ : Type u) [CommRing Λ]

/-- **`H^(n+1)_c({y}, F) = 0`** for a closed point `y` with algebraically closed residue field. -/
theorem hc_closedPt_eq_zero [IsAlgClosed (Y.residueField y)] (hy : IsClosed ({y} : Set Y)) (F : EtSh Λ Y)
    (n : ℕ) (e : HcSet Λ {y} F (n + 1)) : e = 0 := by
  have : IsClosedImmersion (Y.fromSpecResidueField y) := isClosed_singleton_iff_isClosedImmersion.mp hy
  revert e
  rw [← Scheme.range_fromSpecResidueField y]
  intro e
  apply (hcRangeEquiv (Y.fromSpecResidueField y) F (n + 1)).injective
  rw [map_zero]
  exact H_ptOf_eq_zero y Λ _ n _

end Point

section P1

end P1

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

theorem P1.H_add_three_eq_zero (n : ℕ) (e : H Λ (unitSh Λ (P1 k)) (n + 3)) : e = 0 :=
  (P1.subsingleton_h_add_three' k l hl m hΛ n).elim e 0

end Curves

end RamanujanPetersson.EtCompact.CurveHn

end

end

-- ===== S4.Def_RP_EtCompact_An =====
section

/-!
# S4-EtCompact, part 16: affine spaces `A^n ⊆ (P^1)^n` (O6, explicit compactifications)

`Cpt.ofProper f`: the trivial compactification of a proper map. `AnData K n` builds, by induction,
`A^(n+1) := A^1 ×_K A^n` with its structure map to `Spec K` and the product compactification
`A^(n+1) ⊆ P^1 ×_K (P^1)^n` (`Cpt.prod`). `An K n`, `An.toSpecK K n`, `An.cpt K n`; the coordinate projection
`An.proj K n : A^(n+1) ⟶ A^n` (forgetting the new coordinate) is compactified by the `P^1`-bundle
`An.projCpt K n : Cpt (An.proj K n)` (`A1.cptOver`).
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits

noncomputable section

namespace RamanujanPetersson.EtCompact

universe u

namespace Cpt

end Cpt

variable (K : Type u) [Field K]

/-- **The `P^1`-bundle compactification of the coordinate projection** `A^(n+1) ⟶ A^n`. -/
def An.projCpt (n : ℕ) : Cpt (An.proj K n) := A1.cptOver K (An.toSpecK K n)

end RamanujanPetersson.EtCompact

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

/-- **`T ≃ₗ[Λ] Λ` at a primitive root `ζ`** (`λ ⊗ ζ^k ↦ kλ`). -/
def twTEquiv : TwT K Λ N ≃ₗ[Λ] Λ :=
  LinearEquiv.ofLinear (fwd hζ hΛ) (bwd hζ)
    (LinearMap.ext fun r => by
      show fwdZ hζ hΛ (r ⊗ₜ zetaA hζ) = r
      rw [fwdZ_tmul, chi_zetaA, mul_one])
    (by
      apply TensorProduct.AlgebraTensorModule.curry_injective
      refine LinearMap.ext fun r => LinearMap.ext fun a => ?_
      show (fwdZ hζ hΛ (r ⊗ₜ a)) ⊗ₜ zetaA hζ = r ⊗ₜ a
      obtain ⟨k, rfl, hk⟩ := exists_eq_zsmul hζ hΛ a
      rw [fwdZ_tmul, hk, ← TensorProduct.smul_tmul, zsmul_eq_mul, mul_comm])

theorem twTEquiv_symm_apply (r : Λ) : (twTEquiv hζ hΛ).symm r = r ⊗ₜ zetaA hζ := rfl

/-- `T^{⊗k} ≃ Λ` at `ζ`. -/
def powTriv (k : ℕ) : TensorPower Λ k (TwT K Λ N) ≃ₗ[Λ] Λ :=
  (PiTensorProduct.congr fun _ => twTEquiv hζ hΛ).trans
    (PiTensorProduct.constantBaseRingEquiv (Fin k) Λ).toLinearEquiv

/-- **The trivialisation `twM n ≅ Λ` at `ζ`.** -/
def twMTriv : (n : ℤ) → (twM K Λ N n ≅ ModuleCat.of Λ Λ)
  | Int.ofNat k => (powTriv hζ hΛ k).toModuleIso
  | Int.negSucc k => ((powTriv hζ hΛ (k + 1)).symm.dualMap.trans (LinearMap.ringLmapEquivSelf Λ Λ Λ)).toModuleIso

end Mod

section Root

end Root

section Sh

variable (K : Type u) [Field K] (Λ : Type u) [CommRing Λ] (N : ℕ)

variable {K Λ N} [NeZero N]

/-- **The trivialisation `Λ(n) ≅ Λ` attached to a primitive `N`-th root of unity `ζ`.** -/
def twTriv {ζ : K} (hζ : IsPrimitiveRoot ζ N) (hΛ : ((N : ℕ) : Λ) = 0) (X : Scheme.{u}) (n : ℤ) :
    tw K Λ N X n ≅ unitSh Λ X :=
  (constantSheaf X.smallEtaleTopology (ModuleCat.{u} Λ)).mapIso (twMTriv hζ hΛ n)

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

/-- **`κ` commutes with scalars.** -/
theorem kappa_smul {G : EtSh Λ (Spec (CommRingCat.of A))} (hG : IsLisse Λ G)
    {c c' : Pi1 A K → stalk Λ G (genPt A)} (hc : IsCocycle (EssSurj.fibRep A K G hG) c)
    (hcl : IsLocallyConstant c) (hc' : IsCocycle (EssSurj.fibRep A K G hG) c')
    (hcl' : IsLocallyConstant c') (r : Λ) (h : ∀ τ, c' τ = r • c τ) :
    kappa A K hG c' hc' hcl' = r • kappa A K hG c hc hcl := by
  rw [← kappa_comp A K hG hG hc hcl hc' hcl' (r • 𝟙 G) (fun τ => by rw [gs_smul_apply', gs_id_apply, h]),
    Abelian.Ext.mk₀_smul, Abelian.Ext.comp_smul, Abelian.Ext.comp_mk₀_id]

end Kappa

end RamanujanPetersson.EtPBC.C3

end

end

-- ===== S4.Def_RP_EtPBC_C3_Tr =====
section

/-!
# S4-EtPBC-C3, part 5: `H^*_c(A^1_K, Λ(n))`, `Λ`-linearly in degree 2

Context: `K` algebraically closed, `l` prime invertible in `K`, `l^m Λ = 0` (`hΛ : ∀ x, l^m • x = 0`, the
`S4-EtPBC-C2` form). The twists are `tw K Λ (l^m) X n` (`Def_RP_EtPBC_C3_Tw`).

* `lpow_cast`, `lpow_succ_cast`, `lpow_ne_zero`: `(l^m : Λ) = 0`, `(l^(m+1) : Λ) = 0`, `(l^m : K) ≠ 0`;
* `zetaL K l hl m`: the chosen primitive `l^m`-th root of unity (`zeta0`); `twTrivL : Λ(n) ≅ Λ` at `zetaL`;
* `A1.hcTwL`: `H^q_c(A^1, Λ(n)) ≃ₗ[Λ] H^q_c(A^1, Λ)`;
* **`A1.nonempty_hc2EquivL`**: `H^2_c(A^1_k, Λ) ≃ₗ[Λ] Λ` (the `Λ`-linear Kummer chain `LinB`, `LinB2`, `LinC`,
  `LinC2`, `LinG`); the named trace `tr` built from it is in `Def_RP_EtPBC_C3_TrL`;
* `A1.hc_unit_eq_zero`, `A1.hc_tw_eq_zero`: `H^q_c(A^1_K, Λ) = H^q_c(A^1_K, Λ(n)) = 0` for `q ≠ 2`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits

noncomputable section

namespace RamanujanPetersson.EtPBC.C3

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtLin
  RamanujanPetersson.EtCompact.CurveHn

universe u

section Num

end Num

section Triv

variable (K : Type u) [Field K] [IsAlgClosed K] (Λ : Type u) [CommRing Λ] (l : ℕ) [Fact l.Prime]
  (hl : (l : K) ≠ 0) (m : ℕ) (hΛ : ∀ x : Λ, (l ^ m) • x = 0)

/-- **`Λ(n) ≅ Λ`** on any scheme, trivialised at `zetaL`. -/
def twTrivL (X : Scheme.{u}) (n : ℤ) : tw K Λ (l ^ m) X n ≅ unitSh Λ X :=
  twTriv (isPrimitiveRoot_zetaL K l hl m) (lpow_cast l m hΛ) X n

end Triv

section Hc2

end Hc2

section Van

end Van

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

variable (Λ) in
/-- **`pbcEquiv`, `Λ`-linearly**: `(R^q g_* F)_s ≃ₗ[Λ] H^q(P_s, ι^* F)`. -/
def pbcEquivL (hg : PBCGood Λ g s) (F : EtSh Λ P) (q : ℕ) :
    ToType ((s.stalkF Λ).obj (((push g Λ).rightDerived q).obj F)) ≃ₗ[Λ] H Λ ((pull (fibι g s) Λ).obj F) q :=
  (pbcEquiv g s hg F q).toLinearEquiv (pbcEquiv_smul g s hg F q)

end Good

end RamanujanPetersson.EtLin

end

end

-- ===== S4.Def_RP_EtPBC_C3_Spk =====
section

/-!
# S4-EtPBC-C3, part 4a: fibres at a point with `s.pt` an isomorphism; sheaves on `Spec Ω` from stalks

* `isoFib c s : CptIso (fibCpt c s) c` when `s.pt` is an isomorphism (`K`-rational points);
* `extPullEquiv_smul` (generic): `extPullEquiv` is linear;
* **`isoUnitOfStalk`**: a sheaf on `Spec Ω` (`Ω` separably closed) with stalk `≃ₗ Λ` is `≅ Λ` (`ffSpec`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits

noncomputable section

namespace RamanujanPetersson.EtPBC.C3

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtPBC RamanujanPetersson.EtCompact
  RamanujanPetersson.EtPBC.C1 RamanujanPetersson.EtPBC.C2 RamanujanPetersson.EtLin

universe u

section Fib

end Fib

section Gen

variable {C C' : Type*} [Category C] [Category C'] [Abelian C] [Abelian C']
  (L : C ⥤ C') [L.Additive] [PreservesFiniteLimits L] [PreservesFiniteColimits L]
  {R : Type*} [Ring R] [Linear R C] [Linear R C'] [L.Linear R]

/-- **`extPullEquiv` commutes with scalars** (generic; the `HasExt` instances are implicit, so a concrete use
carries exactly the instance terms of its statement). -/
theorem extPullEquiv_smul {hC : HasExt.{u} C} {hC' : HasExt.{u} C'} {hC₂ : HasExt.{u} C}
    {hC₂' : HasExt.{u} C'} {hC₃ : HasExt.{u} C} {A M : C} {A' : C'} (v : A' ⟶ L.obj A) [IsIso v] (n : ℕ)
    (hL : Function.Bijective (fun x : @Abelian.Ext.{u} C _ _ hC₃ A M n =>
      @Abelian.Ext.mapExactFunctor C _ _ C' _ _ L _ _ _ hC₂ hC₂' A M n x)) (r : R) (x : Abelian.Ext.{u} A M n) :
    extPullEquiv (hC := hC) (hC' := hC') L v n hL (r • x) =
      r • extPullEquiv (hC := hC) (hC' := hC') L v n hL x := by
  rw [extPullEquiv_apply, extPullEquiv_apply, Functor.mapExactFunctor_smul, Abelian.Ext.comp_smul]

end Gen

section SpecOmega

end SpecOmega

end RamanujanPetersson.EtPBC.C3

end

end

-- ===== S4.Def_RP_EtLeray_An =====
section

/-!
# S4-EtLeray, part 14: compact-support Leray for `A^(n+1) ⟶ A^n` (O4)

`An.cpt K (n + 1) = (A1.cpt K).prod (An.cpt K n)` and `An.projCpt K n = (A1.cpt K).baseChange (An.toSpecK K n)`,
so `hcLerayEquiv` applies; proper base change at the closed points comes from `EtPBC.good_cptOver`.
* `anZ_noeth_loft`: the closures `Z_n` are Noetherian and of finite type over `K`;
* `good_an`: `PBCGood` for `P^1 ×_K Z_n ⟶ Z_n` at every closed point;
* **`anLerayEquiv`**: `H^k_c(A^n, R^i pr_! F) ≃+ H^(k+i)_c(A^(n+1), F)` when `R^q pr_! F = 0` for `q ≠ i`;
* **`isZero_rshriek_an`**: `R^q pr_! F = 0` once the compact-support cohomology of the fibres over the closed
  points vanishes in degree `q`.
-/

set_option autoImplicit false

open CategoryTheory Limits AlgebraicGeometry

noncomputable section

namespace RamanujanPetersson.EtLeray

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtPBC

variable (K : Type) [Field K]

variable [IsAlgClosed K] (Λ : Type) [CommRing Λ] [IsNoetherianRing Λ] [Finite Λ]
  (p : ℕ) [ExpChar K p] [PerfectRing K p] (l : ℕ) [Fact l.Prime] (hl : (l : K) ≠ 0) (m : ℕ)
  (hΛ : ∀ x : Λ, (l ^ m) • x = 0)

include p l hl m hΛ in
/-- Proper base change for `P^1 ×_K Z_n ⟶ Z_n` at the closed points. -/
theorem good_an (n : ℕ) (x : (An.cpt K n).Z) (hx : IsClosed ({x} : Set (An.cpt K n).Z)) :
    PBCGood Λ (prZ (A1.cpt K) (An.cpt K n)) (geomPtAt x) :=
  haveI := (anZ_noeth_loft K n).1
  haveI := (anZ_noeth_loft K n).2
  haveI := isIso_geomPtAt ((An.cpt K n).i ≫ (An.cpt K n).fbar) x hx
  good_cptOver K Λ p l hl m hΛ ((An.cpt K n).i ≫ (An.cpt K n).fbar) (geomPtAt x)

end RamanujanPetersson.EtLeray

end

end

-- ===== S4.Def_RP_EtPBC_C3_An1 =====
section

/-!
# S4-EtPBC-C3, part 10: `A^1` as `An K 1`

`An.cpt K 1 = (A1.cpt K).prod (Cpt.ofProper (𝟙 _))` and `An.projCpt K 0 = (A1.cpt K).baseChange (𝟙 _)` are two
compactifications of `A^1_K ⟶ Spec K`:

* `prodIdIso c : CptIso (c.prod (Cpt.ofProper (𝟙 B))) (c.baseChange (𝟙 B))` (identities, `pullback.map` on the closures);
* **`an1Iso K : CptIso (An.cpt K 1) (An.projCpt K 0)`**;
* **`an1RIso`**: `R^q (An.cpt K 1)_! F ≅ R^q (An.projCpt K 0)_! F` (`cptTr`, `pullIdIso`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

open AlgebraicGeometry CategoryTheory Limits

noncomputable section

namespace RamanujanPetersson.EtPBC.C3

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtPBC.C1
  RamanujanPetersson.EtLeray

universe u

section Gen

end Gen

variable (K : Type u) [Field K]

/-- **`An.cpt K 1` and `An.projCpt K 0` are isomorphic compactification data.** -/
def an1Iso : CptIso (An.cpt K 1) (An.projCpt K 0) := prodIdIso (A1.cpt K)

end RamanujanPetersson.EtPBC.C3

end

end


