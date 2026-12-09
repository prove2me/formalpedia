-- Prove2me | Definitions.hex_7d.hex_01.Def_RPLib_FX_EtArithB1_012
-- name    : RPLib_FX_EtArithB1_012
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-09T07:59:31.440935+00:00
-- url     : https://prove2.me/theorems/7d01b490-abec-556a-acd2-b4808098664e
-- title:
--   Arithmetic monodromy of lisse Weil sheaves on the affine line and Frobenius elements, library file 012
-- statement:
--   File 012 of the library for the arithmetic monodromy of lisse Weil sheaves on the affine line: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtPi1Geo_Cmp`: S4-EtPi1Geo, G4 (Cmp): `π₁(A'_K) ≅ π₁^geo(A')` as conjugation by a field identification
--   * `S4.Def_RP_EtPi1Geo_InstA1`: S4-EtPi1Geo, G6 (InstA1): `cmp` for `A¹`: `π₁(k[X], FK) ≃ₜ* π₁^geo(𝔽_q[X], 𝔽_q(X))`
--   * `S4.Def_RP_EtArith_B1_Sig`: S4-EtArith-B1 (7), PI1-SIGMA (i): `σ`-compatibility of `cmp` (generic, any `A'` in EtPi1Geo (1)'s scope)
--   * `S4.Def_RP_EtArith_B1_SigInst`: S4-EtArith-B1, PI1-SIGMA instances: `σ̃` extends the coefficientwise Frobenius `τ_K` (A¹, A², generic)
--   * `S4.Def_RP_EtArith_B1_Phi`: S4-EtArith-B1 (8), part 1: the Weil Frobenius `Φ_η` and the arithmetic monodromy group `Γ_G`
--   * `S4.Def_RP_EtArith_B1_CurvB`: S4-EtArith-B1 (8) Curve, step C2: the Frobenius chain with explicit Galois elements
--   * `S4.Def_RP_EtArith_B1_ExtH`: S4-EtArith-B1 (8) ExtH: the arithmetic representation of a lisse Weil sheaf (finite `Λ`)
--   * `S4.Def_RP_EtArith_B1_CurvD`: S4-EtArith-B1 (8) Curve, step C4: the pro-chart of `A¹_{𝔽_q}` inside the generic integral closure
--
--   **Formalization note.** One file of a library formalizing the arithmetic monodromy of lisse Weil sheaves of $\Lambda$-modules on $\mathbb A^1$ over an algebraically closed field $k$ algebraic over $\mathbb F_q$ (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`): the étale fundamental group `Pi1 A K` = $\operatorname{Gal}(K_U/K)$ of the maximal extension unramified over $A$, the comparison `cmpA1` of $\pi_1(k[X])$ with the geometric fundamental group of $\mathbb A^1_{\mathbb F_q}$, the Frobenius conjugation `sigTA1`, the generic-stalk Frobenius `PhiU` of a Weil structure, the arithmetic monodromy representation `rhoArA1` (unique extension of the geometric monodromy with open kernel sending a Frobenius lift to `PhiU`), the specialization identification `spKL` of stalks at $k$-points with the generic stalk, and the agreement `charpoly_rhoArA1_of_isFrobPt`: a Frobenius element at the place of a point $x$ over $\mathbb F_{q^r}$ acts on the generic stalk with the characteristic polynomial of the stalk Frobenius `arithPtL` at $x$. It builds on the étale sheaf, compact support, proper base change, Weil sheaf and closed point libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtPBCB_*`, `RPLib_FX_EtPBCC1_*` ... `RPLib_FX_EtPBCC4_*`, `RPLib_FX_EtArithA_*`, `RPLib_FX_EtArithP_*`). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   P. Deligne, Cohomologie étale (SGA 4 1/2), Rapport, §1-2; SGA 1, Exposé V (fundamental group); E. Freitag, R. Kiehl, Étale Cohomology and the Weil Conjecture, Springer (1988), Chapter I

import Mathlib
import Definitions.hex_e5.hex_6c.Def_RPLib_FX_EtArithB1_011

/-!
# Arithmetic monodromy of lisse Weil sheaves on the affine line, library file 012

Declarations of the formalization of the arithmetic monodromy representation rhoArA1 of a lisse Weil
sheaf on A^1 over an algebraic closure of F_q (unique extension of the geometric monodromy with open
kernel sending a Frobenius lift to the generic-stalk Frobenius), the specialization identification of
stalks at k-points, and its agreement with Frobenius elements at places (charpoly_rhoArA1_of_isFrobPt),
re-hosted declaration by declaration from the library modules below, on top of the étale sheaf, compact
support, proper base change, Weil sheaf and closed point libraries RPLib_FX_EtPBC*, RPLib_FX_EtPBCC1..C4,
RPLib_FX_EtArithA_* and RPLib_FX_EtArithP_*. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_EtPi1Geo_Cmp`: S4-EtPi1Geo, G4 (Cmp): `π₁(A'_K) ≅ π₁^geo(A')` as conjugation by a field identification
* `S4.Def_RP_EtPi1Geo_InstA1`: S4-EtPi1Geo, G6 (InstA1): `cmp` for `A¹`: `π₁(k[X], FK) ≃ₜ* π₁^geo(𝔽_q[X], 𝔽_q(X))`
* `S4.Def_RP_EtArith_B1_Sig`: S4-EtArith-B1 (7), PI1-SIGMA (i): `σ`-compatibility of `cmp` (generic, any `A'` in EtPi1Geo (1)'s scope)
* `S4.Def_RP_EtArith_B1_SigInst`: S4-EtArith-B1, PI1-SIGMA instances: `σ̃` extends the coefficientwise Frobenius `τ_K` (A¹, A², generic)
* `S4.Def_RP_EtArith_B1_Phi`: S4-EtArith-B1 (8), part 1: the Weil Frobenius `Φ_η` and the arithmetic monodromy group `Γ_G`
* `S4.Def_RP_EtArith_B1_CurvB`: S4-EtArith-B1 (8) Curve, step C2: the Frobenius chain with explicit Galois elements
* `S4.Def_RP_EtArith_B1_ExtH`: S4-EtArith-B1 (8) ExtH: the arithmetic representation of a lisse Weil sheaf (finite `Λ`)
* `S4.Def_RP_EtArith_B1_CurvD`: S4-EtArith-B1 (8) Curve, step C4: the pro-chart of `A¹_{𝔽_q}` inside the generic integral closure
-/

set_option autoImplicit false

-- ===== S4.Def_RP_EtPi1Geo_Cmp =====
section

/-!
# S4-EtPi1Geo, G4 (Cmp): `π₁(A'_K) ≅ π₁^geo(A')` as conjugation by a field identification

`A'` a domain with fraction field `F` (characteristic `p`), `FK ⊇ F` algebraic and generated by constants
(`hgen`), `AK` an `A'`-algebra integral over `A'` with `AK → FK` (e.g. `A'_K = K ⊗ A'`, `FK = Frac A'_K`).
* `phiFK : FK →ₐ[F] F̄`, `iotaK : F̄ ≃ₐ[F] F̄K` (`FK`-linear for `phiFK`);
* `jι` (S4-EtPi1) is bijective (`jK_surjective`, by the descent `mem_maxUnram_of_unrIn_const`);
  **`iota : maxUnram AK FK ≃ₐ[F] maxUnram A' F`** its inverse, `iota_algebraMap` (`ι` is `phiFK` on `FK`);
* **`cmp : Pi1 AK FK ≃ₜ* pi1geo A' F q`** (`q = p ^ e`, `FK` containing the constants of `F̄K`: `hcl`),
  **`cmp_apply`**: `cmp g x = iota (g (iota.symm x))`.
-/

set_option autoImplicit false

namespace RamanujanPetersson
namespace EtPi1Geo

open Polynomial IntermediateField CurveCoh GalCover Lefschetz

noncomputable section

section Cmp

variable (p : ℕ) [hp : Fact p.Prime] (A' F FK AK : Type) [CommRing A'] [IsDomain A'] [Field F] [Algebra A' F]
  [IsFractionRing A' F] [CharP F p] [Field FK] [Algebra F FK] [Algebra A' FK] [IsScalarTower A' F FK]
  [Algebra.IsAlgebraic F FK] [CommRing AK] [Algebra A' AK] [Algebra AK FK] [IsScalarTower A' AK FK]
  [Algebra.IsIntegral A' AK]

variable (q : ℕ)

theorem cmpHom_surjective (hgen : ∀ c : FK, c ∈ adjoin F {x : FK | IsConst p x}) (hq : ∃ e, 0 < e ∧ q = p ^ e)
    (hcl : ∀ x : AlgebraicClosure FK, IsConst p x → ∃ c : FK, algebraMap FK _ c = x) :
    Function.Surjective (cmpHom p A' F FK AK q hq hcl) := fun τ => by
  refine ⟨conjPi1 p A' F FK AK q hgen hq τ, Subtype.ext ?_⟩
  rw [cmpHom_coe]
  refine (EtPi1.pi1Fun_eq_iff (A := A') (A' := AK) (iotaK F FK).toAlgHom _ _).2 fun y => ?_
  show _ = jEquiv p A' F FK AK hgen ((τ : Pi1 A' F) ((jEquiv p A' F FK AK hgen).symm
    (jEquiv p A' F FK AK hgen y)))
  rw [AlgEquiv.symm_apply_apply]
  rfl

/-- `cmp` as a group isomorphism. -/
def cmpEquiv (hgen : ∀ c : FK, c ∈ adjoin F {x : FK | IsConst p x}) (hq : ∃ e, 0 < e ∧ q = p ^ e)
    (hcl : ∀ x : AlgebraicClosure FK, IsConst p x → ∃ c : FK, algebraMap FK _ c = x) :
    Pi1 AK FK ≃* pi1geo A' F q :=
  MulEquiv.ofBijective (cmpHom p A' F FK AK q hq hcl)
    ⟨cmpHom_injective p A' F FK AK q hgen hq hcl, cmpHom_surjective p A' F FK AK q hgen hq hcl⟩

/-- **PI1-CMP**: `π₁(AK) ≃ₜ* π₁^geo(A')`, conjugation by `iota`. -/
def cmp (hgen : ∀ c : FK, c ∈ adjoin F {x : FK | IsConst p x}) (hq : ∃ e, 0 < e ∧ q = p ^ e)
    (hcl : ∀ x : AlgebraicClosure FK, IsConst p x → ∃ c : FK, algebraMap FK _ c = x) :
    Pi1 AK FK ≃ₜ* pi1geo A' F q :=
  have hc : Continuous (cmpEquiv p A' F FK AK q hgen hq hcl) :=
    (EtPi1.pi1Fun_continuous (A := A') (A' := AK) (iotaK F FK).toAlgHom).subtype_mk _
  have : T2Space (Pi1 A' F) := krullTopology_t2
  { cmpEquiv p A' F FK AK q hgen hq hcl with
    continuous_toFun := hc
    continuous_invFun :=
      (Continuous.homeoOfEquivCompactToT2 (f := (cmpEquiv p A' F FK AK q hgen hq hcl).toEquiv) hc).symm.continuous }

theorem cmp_coe (hgen : ∀ c : FK, c ∈ adjoin F {x : FK | IsConst p x}) (hq : ∃ e, 0 < e ∧ q = p ^ e)
    (hcl : ∀ x : AlgebraicClosure FK, IsConst p x → ∃ c : FK, algebraMap FK _ c = x) (σ : Pi1 AK FK) :
    (cmp p A' F FK AK q hgen hq hcl σ : Pi1 A' F) =
      EtPi1.pi1Fun (A := A') (A' := AK) (iotaK F FK).toAlgHom σ := rfl

/-- **`cmp_apply`**: `cmp g = ι ∘ g ∘ ι⁻¹`. -/
theorem cmp_apply (hgen : ∀ c : FK, c ∈ adjoin F {x : FK | IsConst p x}) (hq : ∃ e, 0 < e ∧ q = p ^ e)
    (hcl : ∀ x : AlgebraicClosure FK, IsConst p x → ∃ c : FK, algebraMap FK _ c = x) (σ : Pi1 AK FK)
    (x : maxUnram A' F) :
    (cmp p A' F FK AK q hgen hq hcl σ : Pi1 A' F) x =
      iota p A' F FK AK hgen (σ ((iota p A' F FK AK hgen).symm x)) := by
  rw [cmp_coe p A' F FK AK q hgen hq hcl]
  show _ = (jEquiv p A' F FK AK hgen).symm (σ (jEquiv p A' F FK AK hgen x))
  rw [AlgEquiv.eq_symm_apply]
  exact EtPi1.pi1Fun_apply _ σ x

end Cmp

end

end EtPi1Geo
end RamanujanPetersson


end

-- ===== S4.Def_RP_EtPi1Geo_InstA1 =====
section

/-!
# S4-EtPi1Geo, G6 (InstA1): `cmp` for `A¹`: `π₁(k[X], FK) ≃ₜ* π₁^geo(𝔽_q[X], 𝔽_q(X))`

`k` algebraically closed and algebraic over the finite field `𝔽_q`, `FK = Frac k[X]` (any `IsFractionRing`).
The algebras `𝔽_q[X] → k[X]`, `𝔽_q[X] → FK`, `𝔽_q(X) → FK`, `k → FK` are local (`algPK`, `algPF`, `algRF`,
`algKF`); the field hypotheses of `cmp` are `hgen_A1`, `hcl_A1`, `isAlgebraic_A1`, `hq_A1`; the ring one
`isIntegral_A1`. Exports **`cmpA1`**, **`iotaA1`** (a ring isomorphism), **`cmpA1_apply`**, and the
restriction lemmas **`iotaA1_algebraMap`**, **`iotaA1_C`** (`k` goes to the constants through `kA1`),
**`iotaA1_X`** (`X ↦ X`), `kA1_surj` (every constant of `𝔽_q(X)‾` is `kA1 c`).
-/

set_option autoImplicit false

namespace RamanujanPetersson
namespace EtPi1Geo

open Polynomial IntermediateField CurveCoh

noncomputable section

section A1

end A1

section CmpA1

variable (p : ℕ) [Fact p.Prime] (Fq k FK : Type) [Field Fq] [Fintype Fq] [CharP Fq p] [Field k] [IsAlgClosed k]
  [Algebra Fq k] [Algebra.IsAlgebraic Fq k] [Field FK] [Algebra k[X] FK] [IsFractionRing k[X] FK]

/-- **PI1-CMP for `A¹`**: `π₁(k[X], FK) ≃ₜ* π₁^geo(𝔽_q[X], 𝔽_q(X))`, conjugation by `iotaA1`. -/
def cmpA1 : Pi1 k[X] FK ≃ₜ* pi1geo Fq[X] (RatFunc Fq) (Fintype.card Fq) :=
  letI := algPK Fq k; letI := algPF Fq k FK; letI := algRF Fq k FK
  haveI := tower_PRF Fq k FK; haveI := tower_PKF Fq k FK
  haveI := charP_RF Fq p; haveI := isAlgebraic_A1 Fq k FK p; haveI := isIntegral_A1 Fq k p
  cmp p Fq[X] (RatFunc Fq) FK k[X] (Fintype.card Fq) (hgen_A1 Fq k FK p) (hq_A1 Fq p) (hcl_A1 k FK p)

/-- **The field identification for `A¹`**: `maxUnram k[X] FK ≃+* maxUnram 𝔽_q[X] 𝔽_q(X)`. -/
def iotaA1 : maxUnram k[X] FK ≃+* maxUnram Fq[X] (RatFunc Fq) :=
  letI := algPK Fq k; letI := algPF Fq k FK; letI := algRF Fq k FK
  haveI := tower_PRF Fq k FK; haveI := tower_PKF Fq k FK
  haveI := charP_RF Fq p; haveI := isAlgebraic_A1 Fq k FK p; haveI := isIntegral_A1 Fq k p
  (iota p Fq[X] (RatFunc Fq) FK k[X] (hgen_A1 Fq k FK p)).toRingEquiv

/-- **`cmpA1_apply`**: `cmpA1 g = ι ∘ g ∘ ι⁻¹`. -/
theorem cmpA1_apply (σ : Pi1 k[X] FK) (x : maxUnram Fq[X] (RatFunc Fq)) :
    (cmpA1 p Fq k FK σ : Pi1 Fq[X] (RatFunc Fq)) x = iotaA1 p Fq k FK (σ ((iotaA1 p Fq k FK).symm x)) := by
  letI := algPK Fq k; letI := algPF Fq k FK; letI := algRF Fq k FK
  haveI := tower_PRF Fq k FK; haveI := tower_PKF Fq k FK
  haveI := charP_RF Fq p; haveI := isAlgebraic_A1 Fq k FK p; haveI := isIntegral_A1 Fq k p
  exact cmp_apply p Fq[X] (RatFunc Fq) FK k[X] (Fintype.card Fq) (hgen_A1 Fq k FK p) (hq_A1 Fq p)
    (hcl_A1 k FK p) σ x

/-- The `𝔽_q(X)`-embedding `FK → 𝔽_q(X)‾` (`phiFK`). -/
def phiA1 : FK →+* AlgebraicClosure (RatFunc Fq) :=
  letI := algRF Fq k FK
  haveI := isAlgebraic_A1 Fq k FK p
  (phiFK (RatFunc Fq) FK).toRingHom

omit [IsAlgClosed k] in
/-- **Restriction lemma**: `ι` is `phiA1` on `FK`. -/
theorem iotaA1_algebraMap (c : FK) :
    (iotaA1 p Fq k FK (algebraMap FK (maxUnram k[X] FK) c) : AlgebraicClosure (RatFunc Fq)) = phiA1 p Fq k FK c := by
  letI := algPK Fq k; letI := algPF Fq k FK; letI := algRF Fq k FK
  haveI := tower_PRF Fq k FK; haveI := tower_PKF Fq k FK
  haveI := charP_RF Fq p; haveI := isAlgebraic_A1 Fq k FK p; haveI := isIntegral_A1 Fq k p
  exact iota_algebraMap p Fq[X] (RatFunc Fq) FK k[X] (hgen_A1 Fq k FK p) c

end CmpA1

end

end EtPi1Geo
end RamanujanPetersson


end

-- ===== S4.Def_RP_EtArith_B1_Sig =====
section

/-!
# S4-EtArith-B1 (7), PI1-SIGMA (i): `σ`-compatibility of `cmp` (generic, any `A'` in EtPi1Geo (1)'s scope)

In S4-EtPi1Geo's `Cmp` setting (`A' ⊆ F`, `AK ⊆ FK`, `hgen`, `hcl`), for `φ ∈ π₁(A')`:
* **`sigT φ`** `:= ι⁻¹ ∘ φ ∘ ι` (EtPi1Geo's `conjAlg`), an `F`-automorphism of `maxUnram AK FK`; `sigT_apply`,
  `sigT_symm_eq` (`(sigT φ)⁻¹ = sigT φ⁻¹`);
* `sigT_algebraMap_mem`: `σ̃` maps `FK` into `FK` (constants go to constants; `hgen`, `hcl`);
* **`adSig φ : π₁(AK) ≃ₜ* π₁(AK)`**, `g ↦ σ̃ g σ̃⁻¹` (`σ̃` normalizes `π₁(AK)`), `adSig_apply`;
* **`cmp_adSig`**: `cmp (σ̃ g σ̃⁻¹) = φ · cmp g · φ⁻¹`;
* **`sigT_algebraMap_of_frob`** (restriction): if `φ` acts on the constants as `x ↦ x^Q` and `θ : FK →ₐ[F] FK`
  acts so on the constants of `FK`, then `σ̃` extends `θ`.
This covers `k'[T]_g` (curves, the one-variable row PI1-SIGMA-CURVE) and `k'[T1, T2]` alike.
-/

set_option autoImplicit false
set_option linter.style.haveILetI false

namespace RamanujanPetersson
namespace EtArithB1

open IntermediateField CurveCoh GalCover EtPi1Geo Lefschetz

noncomputable section

section Sig

variable (p : ℕ) [hp : Fact p.Prime] (A' F FK AK : Type) [CommRing A'] [IsDomain A'] [Field F] [Algebra A' F]
  [IsFractionRing A' F] [CharP F p] [Field FK] [Algebra F FK] [Algebra A' FK] [IsScalarTower A' F FK]
  [Algebra.IsAlgebraic F FK] [CommRing AK] [Algebra A' AK] [Algebra AK FK] [IsScalarTower A' AK FK]
  [Algebra.IsIntegral A' AK]

/-- `g ↦ σ̃ g σ̃⁻¹` on `π₁(AK)` (underlying function). -/
def adSigFun (hgen : ∀ c : FK, c ∈ adjoin F {x : FK | IsConst p x})
    (hcl : ∀ x : AlgebraicClosure FK, IsConst p x → ∃ c : FK, algebraMap FK _ c = x) (φ : Pi1 A' F)
    (g : Pi1 AK FK) : Pi1 AK FK :=
  AlgEquiv.ofRingEquiv (f := (sigT p A' F FK AK hgen φ).symm.toRingEquiv.trans
      (g.toRingEquiv.trans (sigT p A' F FK AK hgen φ).toRingEquiv)) (fun c => by
    obtain ⟨c', hc'⟩ := sigT_algebraMap_mem p A' F FK AK hgen hcl φ⁻¹ c
    show sigT p A' F FK AK hgen φ (g ((sigT p A' F FK AK hgen φ).symm (algebraMap FK _ c))) = algebraMap FK _ c
    rw [sigT_symm_eq, hc', g.commutes, ← hc', sigT_apply_inv])

theorem adSigFun_apply (hgen : ∀ c : FK, c ∈ adjoin F {x : FK | IsConst p x})
    (hcl : ∀ x : AlgebraicClosure FK, IsConst p x → ∃ c : FK, algebraMap FK _ c = x) (φ : Pi1 A' F)
    (g : Pi1 AK FK) (y : maxUnram AK FK) :
    adSigFun p A' F FK AK hgen hcl φ g y =
      sigT p A' F FK AK hgen φ (g (sigT p A' F FK AK hgen φ⁻¹ y)) := rfl

/-- **`Ad(σ̃)`** as a group automorphism of `π₁(AK)`: `σ̃` normalizes `π₁(AK)`. -/
def adSigEquiv (hgen : ∀ c : FK, c ∈ adjoin F {x : FK | IsConst p x})
    (hcl : ∀ x : AlgebraicClosure FK, IsConst p x → ∃ c : FK, algebraMap FK _ c = x) (φ : Pi1 A' F) :
    Pi1 AK FK ≃* Pi1 AK FK where
  toFun := adSigFun p A' F FK AK hgen hcl φ
  invFun := adSigFun p A' F FK AK hgen hcl φ⁻¹
  left_inv g := AlgEquiv.ext fun y => by
    rw [adSigFun_apply, adSigFun_apply, inv_inv, sigT_inv_apply, sigT_inv_apply]
  right_inv g := AlgEquiv.ext fun y => by
    rw [adSigFun_apply, adSigFun_apply, inv_inv, sigT_apply_inv, sigT_apply_inv]
  map_mul' g h := AlgEquiv.ext fun y => by
    rw [AlgEquiv.mul_apply, adSigFun_apply, adSigFun_apply, adSigFun_apply, sigT_inv_apply]
    rfl

theorem adSigEquiv_apply (hgen : ∀ c : FK, c ∈ adjoin F {x : FK | IsConst p x})
    (hcl : ∀ x : AlgebraicClosure FK, IsConst p x → ∃ c : FK, algebraMap FK _ c = x) (φ : Pi1 A' F)
    (g : Pi1 AK FK) (y : maxUnram AK FK) :
    adSigEquiv p A' F FK AK hgen hcl φ g y =
      sigT p A' F FK AK hgen φ (g (sigT p A' F FK AK hgen φ⁻¹ y)) := rfl

variable (q : ℕ)

/-- **PI1-SIGMA (i)**: `cmp (σ̃ g σ̃⁻¹) = φ · cmp g · φ⁻¹`. -/
theorem cmp_adSig (hgen : ∀ c : FK, c ∈ adjoin F {x : FK | IsConst p x}) (hq : ∃ e, 0 < e ∧ q = p ^ e)
    (hcl : ∀ x : AlgebraicClosure FK, IsConst p x → ∃ c : FK, algebraMap FK _ c = x) (φ : Pi1 A' F)
    (g : Pi1 AK FK) :
    (cmp p A' F FK AK q hgen hq hcl (adSigEquiv p A' F FK AK hgen hcl φ g) : Pi1 A' F) =
      φ * (cmp p A' F FK AK q hgen hq hcl g : Pi1 A' F) * φ⁻¹ := by
  refine AlgEquiv.ext fun x => ?_
  rw [cmp_apply, adSigEquiv_apply, sigT_apply, sigT_apply, AlgEquiv.apply_symm_apply,
    AlgEquiv.apply_symm_apply, AlgEquiv.mul_apply, AlgEquiv.mul_apply, cmp_apply]

theorem continuous_adSig (hgen : ∀ c : FK, c ∈ adjoin F {x : FK | IsConst p x}) (hq : ∃ e, 0 < e ∧ q = p ^ e)
    (hcl : ∀ x : AlgebraicClosure FK, IsConst p x → ∃ c : FK, algebraMap FK _ c = x) (φ : Pi1 A' F) :
    Continuous (adSigEquiv p A' F FK AK hgen hcl φ) := by
  have h1 : Continuous fun g : Pi1 AK FK => cmp p A' F FK AK q hgen hq hcl (adSigEquiv p A' F FK AK hgen hcl φ g) := by
    refine continuous_induced_rng.2 ?_
    have : (Subtype.val ∘ fun g : Pi1 AK FK => cmp p A' F FK AK q hgen hq hcl (adSigEquiv p A' F FK AK hgen hcl φ g)) =
        fun g => φ * (cmp p A' F FK AK q hgen hq hcl g : Pi1 A' F) * φ⁻¹ :=
      funext fun g => cmp_adSig p A' F FK AK q hgen hq hcl φ g
    rw [this]
    exact (continuous_const.mul (continuous_subtype_val.comp (cmp p A' F FK AK q hgen hq hcl).continuous)).mul
      continuous_const
  have h2 := (cmp p A' F FK AK q hgen hq hcl).symm.continuous.comp h1
  convert h2 using 1
  funext g
  exact ((cmp p A' F FK AK q hgen hq hcl).symm_apply_apply _).symm

/-- **`Ad(σ̃)`** as a topological group automorphism of `π₁(AK)`. -/
def adSig (hgen : ∀ c : FK, c ∈ adjoin F {x : FK | IsConst p x}) (hq : ∃ e, 0 < e ∧ q = p ^ e)
    (hcl : ∀ x : AlgebraicClosure FK, IsConst p x → ∃ c : FK, algebraMap FK _ c = x) (φ : Pi1 A' F) :
    Pi1 AK FK ≃ₜ* Pi1 AK FK :=
  { adSigEquiv p A' F FK AK hgen hcl φ with
    continuous_toFun := continuous_adSig p A' F FK AK q hgen hq hcl φ
    continuous_invFun := continuous_adSig p A' F FK AK q hgen hq hcl φ⁻¹ }

theorem adSig_apply (hgen : ∀ c : FK, c ∈ adjoin F {x : FK | IsConst p x}) (hq : ∃ e, 0 < e ∧ q = p ^ e)
    (hcl : ∀ x : AlgebraicClosure FK, IsConst p x → ∃ c : FK, algebraMap FK _ c = x) (φ : Pi1 A' F)
    (g : Pi1 AK FK) (y : maxUnram AK FK) :
    adSig p A' F FK AK q hgen hq hcl φ g y =
      sigT p A' F FK AK hgen φ (g (sigT p A' F FK AK hgen φ⁻¹ y)) := rfl

theorem adSig_eq (hgen : ∀ c : FK, c ∈ adjoin F {x : FK | IsConst p x}) (hq : ∃ e, 0 < e ∧ q = p ^ e)
    (hcl : ∀ x : AlgebraicClosure FK, IsConst p x → ∃ c : FK, algebraMap FK _ c = x) (φ : Pi1 A' F)
    (g : Pi1 AK FK) : adSig p A' F FK AK q hgen hq hcl φ g = adSigEquiv p A' F FK AK hgen hcl φ g := rfl

/-- **PI1-SIGMA (i)**, homeomorphism form. -/
theorem cmp_adSig' (hgen : ∀ c : FK, c ∈ adjoin F {x : FK | IsConst p x}) (hq : ∃ e, 0 < e ∧ q = p ^ e)
    (hcl : ∀ x : AlgebraicClosure FK, IsConst p x → ∃ c : FK, algebraMap FK _ c = x) (φ : Pi1 A' F)
    (g : Pi1 AK FK) :
    (cmp p A' F FK AK q hgen hq hcl (adSig p A' F FK AK q hgen hq hcl φ g) : Pi1 A' F) =
      φ * (cmp p A' F FK AK q hgen hq hcl g : Pi1 A' F) * φ⁻¹ :=
  cmp_adSig p A' F FK AK q hgen hq hcl φ g

end Sig

end

end EtArithB1
end RamanujanPetersson


end

-- ===== S4.Def_RP_EtArith_B1_SigInst =====
section

/-!
# S4-EtArith-B1, PI1-SIGMA instances: `σ̃` extends the coefficientwise Frobenius `τ_K` (A¹, A², generic)

Generic (S4-EtPi1Geo's `Cmp` setting with `AK ⊆ FK` a fraction field and a coefficient field `k → AK`,
`k` algebraically closed): for `τA : AK ≃+* AK` acting on `k` as `x ↦ x^(p^n)` and fixing `A'`,
* `tauK τA : FK ≃+* FK` (`IsFractionRing.ringEquivOfRingEquiv`), `tauK_algebraMap`;
* `thetaK`: `tauK` is `F`-linear; `thetaK_const`: it is the `p^n`-power on the constants of `FK`;
* **`sigT_hs`**: for a Frobenius lift `φ ∈ π₁(A')` (`IsFrobLift A' F (p^n) φ`), `σ̃ := sigT φ` extends `tauK`:
  `σ̃ (c) = τ_K(c)` on `FK`. This is the semilinearity hypothesis `hs` of `GalConj`/`FibSig` (PI1-SIGMA (ii)).
Instances: `A¹` (`τA1 = mapEquiv (frobK k p r)`, EtArith-A's `sigA1`), `A²` (`τA2 = mapEquiv (mapEquiv ...)`):
`sigTA1/2`, `adSigA1/2`, **`cmpA1_adSigA1`**, **`cmpA2_adSigA2`** (PI1-SIGMA (i)), `sigTA1/2_hs`.
-/

set_option autoImplicit false
set_option linter.style.haveILetI false

namespace RamanujanPetersson
namespace EtArithB1

open IntermediateField CurveCoh GalCover EtPi1Geo Lefschetz Polynomial

noncomputable section

section TauK

end TauK

section Gen

end Gen

section Frob

end Frob

section A1

variable (p : ℕ) [Fact p.Prime] (Fq k FK : Type) [Field Fq] [Fintype Fq] [CharP Fq p] [Field k] [IsAlgClosed k]
  [Algebra Fq k] [Algebra.IsAlgebraic Fq k] [Field FK] [Algebra k[X] FK] [IsFractionRing k[X] FK]

/-- **`Ad(σ̃)` on `π₁(k[X])`**: `g ↦ σ̃ g σ̃⁻¹` (`adSig`). -/
def adSigA1 (φ : Pi1 Fq[X] (RatFunc Fq)) : Pi1 k[X] FK ≃ₜ* Pi1 k[X] FK :=
  letI := algPK Fq k; letI := algPF Fq k FK; letI := algRF Fq k FK
  haveI := tower_PRF Fq k FK; haveI := tower_PKF Fq k FK
  haveI := charP_RF Fq p; haveI := isAlgebraic_A1 Fq k FK p; haveI := isIntegral_A1 Fq k p
  adSig p Fq[X] (RatFunc Fq) FK k[X] (Fintype.card Fq) (hgen_A1 Fq k FK p) (hq_A1 Fq p) (hcl_A1 k FK p) φ

theorem adSigA1_apply (φ : Pi1 Fq[X] (RatFunc Fq)) (g : Pi1 k[X] FK) (y : maxUnram k[X] FK) :
    adSigA1 p Fq k FK φ g y = sigTA1 p Fq k FK φ (g ((sigTA1 p Fq k FK φ).symm y)) := by
  rw [sigTA1_symm]
  letI := algPK Fq k; letI := algPF Fq k FK; letI := algRF Fq k FK
  haveI := tower_PRF Fq k FK; haveI := tower_PKF Fq k FK
  haveI := charP_RF Fq p; haveI := isAlgebraic_A1 Fq k FK p; haveI := isIntegral_A1 Fq k p
  exact adSig_apply p Fq[X] (RatFunc Fq) FK k[X] (Fintype.card Fq) (hgen_A1 Fq k FK p) (hq_A1 Fq p) (hcl_A1 k FK p) φ g y

/-- **PI1-SIGMA (i) for `A¹`**: `cmp (σ̃ g σ̃⁻¹) = φ · cmp g · φ⁻¹`. -/
theorem cmpA1_adSigA1 (φ : Pi1 Fq[X] (RatFunc Fq)) (g : Pi1 k[X] FK) :
    (cmpA1 p Fq k FK (adSigA1 p Fq k FK φ g) : Pi1 Fq[X] (RatFunc Fq)) =
      φ * (cmpA1 p Fq k FK g : Pi1 Fq[X] (RatFunc Fq)) * φ⁻¹ := by
  letI := algPK Fq k; letI := algPF Fq k FK; letI := algRF Fq k FK
  haveI := tower_PRF Fq k FK; haveI := tower_PKF Fq k FK
  haveI := charP_RF Fq p; haveI := isAlgebraic_A1 Fq k FK p; haveI := isIntegral_A1 Fq k p
  exact cmp_adSig' p Fq[X] (RatFunc Fq) FK k[X] (Fintype.card Fq) (hgen_A1 Fq k FK p) (hq_A1 Fq p) (hcl_A1 k FK p) φ g

end A1

section A2

end A2

end

end EtArithB1
end RamanujanPetersson


end

-- ===== S4.Def_RP_EtArith_B1_Phi =====
section

/-!
# S4-EtArith-B1 (8), part 1: the Weil Frobenius `Φ_η` and the arithmetic monodromy group `Γ_G`

FibSig's setting (`σ = specAut τA` on `Spec A`, `s` semilinear over `τK`, `eG : (σ^*G)_η̄ ≅ G_η̄`), and a lisse
sheaf `G` with a Weil structure `φG : σ^*G ≅ G` (the fields of EtArith-A's `WeilSh`):
* **`phiIso` / `PhiU`**: `Φ_η := φ_η̄ ∘ e_G⁻¹ ∈ GL(G_η̄)`; `rhoU = ρ_geo` (`fibRep`) with values in `GL(G_η̄)`;
* **`phi_fibRep`**: `Φ_η ρ_geo(g) = ρ_geo(s g s⁻¹) Φ_η`, i.e. `Φ ρ(g) Φ⁻¹ = ρ(Ad(σ̃) g)` (`PhiU_conj`);
* **`GamGeo = ρ_geo(π₁)`, `GamG = ⟨GamGeo, Φ_η⟩`**: `GamGeo_normal` (normal in `GamG`), `mem_GamG_iff`
  (`GamG = GamGeo · Φ_η^ℤ`), `isCyclic_GamG_quot` (`GamG / GamGeo` cyclic, generated by `Φ_η`);
* instance links: `adPi_sigTA1/2` (`Ad(s)` for `s = sigTA1/2 φ` is `adSigA1/2 φ` of PI1-SIGMA (i)).
Group theory (`supZpow`, `mem_sup_zpowers_iff`, `normal_sup_zpowers`, `isCyclic_sup_zpowers_quot`,
`mem_normalizer_range`) is generic.
-/

set_option autoImplicit false
set_option linter.style.haveILetI false

namespace RamanujanPetersson
namespace EtArithB1

open AlgebraicGeometry CategoryTheory EtSheaves EtSheaves.GenBr

noncomputable section

section Grp

end Grp

section Phi

end Phi

section Links

open Polynomial

variable (p : ℕ) [Fact p.Prime] (Fq k FK : Type) [Field Fq] [Fintype Fq] [CharP Fq p] [Field k] [IsAlgClosed k]
  [Algebra Fq k] [Algebra.IsAlgebraic Fq k] [Field FK] [Algebra k[X] FK] [IsFractionRing k[X] FK]

/-- For `s = sigTA1 φ`, FibSig's `Ad(s)` is PI1-SIGMA (i)'s `adSigA1 φ`. -/
theorem adPi_sigTA1 (φ : Pi1 Fq[X] (RatFunc Fq)) (τK : FK ≃+* FK)
    (hs : ∀ c : FK, sigTA1 p Fq k FK φ (algebraMap FK (maxUnram k[X] FK) c) =
      algebraMap FK (maxUnram k[X] FK) (τK c)) (g : Pi1 k[X] FK) :
    adPi k[X] FK (sigTA1 p Fq k FK φ) τK hs g = adSigA1 p Fq k FK φ g :=
  AlgEquiv.ext fun y => (adSigA1_apply p Fq k FK φ g y).symm

end Links

section Links2

open Polynomial

end Links2

end

end EtArithB1
end RamanujanPetersson


end

-- ===== S4.Def_RP_EtArith_B1_CurvB =====
section

/-!
# S4-EtArith-B1 (8) Curve, step C2: the Frobenius chain with explicit Galois elements

`FrobW`/`FrobCp` with the Galois elements of each step kept: along the orbit `x_j` of a `k`-point there are
`g_j ∈ Gal(η)` with `g_j(𝔓_{x_j}) = τ̃(𝔓_{x_(j+1)})` (`galB (conj g_j)`, prime condition) such that
`spK x_i ∘ orbT i x = (Φ_η g_(i-1)) ⋯ (Φ_η g_0) ∘ spK x` (`spK_orbT'`), hence at a point over `F_(q^r)` the
arithmetic Frobenius is conjugate by `spKL x` to the word `wordL (Φ_η · ρ(g_j)) r` (`spKL_conj_arithPt'`,
`charpoly_word`). `wordL f n = f (n-1) ⋯ f 0`, `map_wordL`, `wordL_succ'`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

namespace RamanujanPetersson.EtArithB1

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtSheaves.GenBr RamanujanPetersson.EtCompact.ResPt
  RamanujanPetersson.EtCompact.GenPt RamanujanPetersson.EtCompact.SpecLift RamanujanPetersson.EtSpecial
  RamanujanPetersson.EtArithP

variable (k : Type) [Field k] [IsAlgClosed k] (A : Type) [CommRing A] [IsDomain A] [Algebra k A]
  [Algebra.FiniteType k A] [IsNoetherianRing A] (K : Type) [IsIntegrallyClosed A] [Field K] [Algebra A K]
  [IsFractionRing A K]
  (τA : A ≃+* A) (s : maxUnram A K ≃+* maxUnram A K) (τK : K ≃+* K)
  (hs : ∀ c : K, s (algebraMap K (maxUnram A K) c) = algebraMap K (maxUnram A K) (τK c))
  (hτ : ∀ a : A, τK (algebraMap A K a) = algebraMap A K (τA a))
  (τk : k ≃+* k) (Λ : Type) [CommRing Λ] (G : EtSh Λ (Spec (CommRingCat.of A)))
  (φG : (pull (EtArithA.specAut τA).hom Λ).obj G ≅ G)

variable (hG : IsLisse Λ G)

include hτ in
/-- **`Frob_x` as an explicit word**: at a point over `F_(q^r)`, `spKL x` conjugates EtArith-P's arithmetic
Frobenius to `wordL (Φ_η ρ(g_j)) r`, with the prime conditions of all steps. -/
theorem spKL_conj_arithPt' (r : ℕ) (x : Spec (CommRingCat.of k) ⟶ Spec (CommRingCat.of A))
    (hP : IsPtOver (EtArithA.sigK τk) (EtArithA.specAut τA) r x)
    (hS : ∀ j, PtSep (orbitPt (EtArithA.sigK τk) (EtArithA.specAut τA) x j))
    (hC : ∀ j, IsClosed ({ptCtr (orbitPt (EtArithA.sigK τk) (EtArithA.specAut τA) x j)} :
      Set (Spec (CommRingCat.of A)))) :
    ∃ gs : ℕ → Gal (genPt A), (∀ j < r, StepCond k A K τA s τK hs hτ τk x gs j) ∧
      (spKL k A Λ G hG x (hS 0) (hC 0)).conj
      ((arithPtL τk (EtArithA.specAut τA) ⟨G, φG⟩ r x hP : _ ≃ₗ[Λ] _) : Module.End Λ _) =
      ((wordL (fun j => PhiU A K τA s τK hs hτ Λ G φG * rhoU A K Λ G hG (genToPi1 A K (gs j))) r :
        (Module.End Λ (stalk Λ G (genPt A)))ˣ) : Module.End Λ (stalk Λ G (genPt A))) := by
  obtain ⟨gs, hgs, e⟩ := spK_orbT' k A K τA s τK hs hτ τk Λ G φG hG r x hS hC
  refine ⟨gs, hgs, LinearMap.ext fun v => ?_⟩
  obtain ⟨y, rfl⟩ := (spKL k A Λ G hG x (hS 0) (hC 0)).surjective v
  rw [LinearEquiv.conj_apply_apply, LinearEquiv.symm_apply_apply, LinearEquiv.coe_coe, arithPtL_apply]
  exact (spK_stkEq k A τA Λ G φG _ (hS 0) (hC 0) (hS r) (hC r) _).trans (e y)

end RamanujanPetersson.EtArithB1

end


end

-- ===== S4.Def_RP_EtArith_B1_ExtH =====
section

/-!
# S4-EtArith-B1 (8) ExtH: the arithmetic representation of a lisse Weil sheaf (finite `Λ`)

For a lisse Weil sheaf `(G, φ_G)` on `A^1_k` (resp. `A^2_k`), `Λ` finite and a Frobenius lift
`φ ∈ π₁(A^1_{𝔽_q})` (resp. `A^2`), with the Weil structure taken along `σ̃ = sigTA1 φ` (resp. `sigTA2 φ`):
**`rhoArA1`** (resp. `rhoArA2`) `: π₁(A^1_{𝔽_q}) →* GL(G_η̄)` is the unique hom with open kernel with
`ρ ∘ cmp = ρ_geo` (`rhoArA1_cmp`) and `ρ(φ) = Φ_η` (`rhoArA1_phi`); `isOpen_ker_rhoArA1`,
`rhoArA1_unique`. Generic inputs: `isOpen_ker_rhoU`, `finite_units_stalk`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Polynomial

noncomputable section

namespace RamanujanPetersson.EtArithB1

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtSheaves.GenBr RamanujanPetersson.EtPi1Geo

section Gen

end Gen

section A1

variable (p : ℕ) [Fact p.Prime] (Fq k FK : Type) [Field Fq] [Fintype Fq] [CharP Fq p] [Field k] [IsAlgClosed k]
  [Algebra Fq k] [Algebra.IsAlgebraic Fq k] [Field FK] [Algebra k[X] FK] [IsFractionRing k[X] FK]
  (φ : Pi1 Fq[X] (RatFunc Fq)) (hφ : CurveCoh.IsFrobLift Fq[X] (RatFunc Fq) (Fintype.card Fq) φ)
  (τA : k[X] ≃+* k[X]) (τK : FK ≃+* FK)
  (hs : ∀ c : FK, sigTA1 p Fq k FK φ (algebraMap FK (maxUnram k[X] FK) c) =
    algebraMap FK (maxUnram k[X] FK) (τK c))
  (hτ : ∀ a : k[X], τK (algebraMap k[X] FK a) = algebraMap k[X] FK (τA a))
  (Λ : Type) [CommRing Λ] [Finite Λ] (G : EtSh Λ (Spec (CommRingCat.of k[X])))
  (φG : (pull (EtArithA.specAut τA).hom Λ).obj G ≅ G) (hG : IsLisse Λ G)

theorem phiA1_conj (g : Pi1 k[X] FK) :
    PhiU k[X] FK τA (sigTA1 p Fq k FK φ) τK hs hτ Λ G φG * rhoU k[X] FK Λ G hG g =
      rhoU k[X] FK Λ G hG ((adSigA1 p Fq k FK φ).toMulEquiv g) *
        PhiU k[X] FK τA (sigTA1 p Fq k FK φ) τK hs hτ Λ G φG := by
  rw [PhiU_conj, adPi_sigTA1]
  rfl

end A1

section A2

end A2

end RamanujanPetersson.EtArithB1

end


end

-- ===== S4.Def_RP_EtArith_B1_CurvD =====
section

/-!
# S4-EtArith-B1 (8) Curve, step C4: the pro-chart of `A¹_{𝔽_q}` inside the generic integral closure

`jA1 : K_U(𝔽_q[X]) → Ω_genS(k[X])` is `ι⁻¹` (EtPi1Geo's `iotaA1`), then `genEmb`, then `sepE`;
`jB : proChart 𝔽_q[X] → B = integralClosure k[X] Ω_genS` its restriction. Equivariance:
* `jB_cmp`: `jB (cmp(g) • b) = galB (conj g) (jB b)` for `g ∈ Gal(η)` (through `genToPi1`);
* `jB_phi`: `jB (φ • b) = twB (jB b)` (`twB` = `τ̃⁻¹` on `B`, `τ̃ = tauS (sigTA1 φ)`);
* `jB_alg`: on `𝔽_q[X]` it is `𝔽_q[X] → k[X] → B`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

noncomputable section

namespace RamanujanPetersson.EtArithB1

open IntermediateField CurveCoh GalCover EtPi1Geo Lefschetz Polynomial
open RamanujanPetersson.EtSheaves RamanujanPetersson.EtSheaves.GenBr RamanujanPetersson.EtCompact.GenPt
  RamanujanPetersson.EtCompact.SpecLift

variable (p : ℕ) [Fact p.Prime] (Fq k FK : Type) [Field Fq] [Fintype Fq] [CharP Fq p] [Field k] [IsAlgClosed k]
  [Algebra Fq k] [Algebra.IsAlgebraic Fq k] [Field FK] [Algebra k[X] FK] [IsFractionRing k[X] FK]

/-- **`J : K_U(𝔽_q[X]) → Ω_genS(k[X])`**: `ι⁻¹`, `genEmb`, `sepE`. -/
def jA1 : maxUnram Fq[X] (RatFunc Fq) →+* (genS k[X]).Ω :=
  (sepE k[X]).toRingHom.comp ((genEmb k[X] FK).comp (iotaA1 p Fq k FK).symm.toRingHom)

theorem jA1_apply (y : maxUnram Fq[X] (RatFunc Fq)) :
    jA1 p Fq k FK y = sepE k[X] (genEmb k[X] FK ((iotaA1 p Fq k FK).symm y)) := rfl

theorem sigTA1_apply (φ : Pi1 Fq[X] (RatFunc Fq)) (z : maxUnram k[X] FK) :
    sigTA1 p Fq k FK φ z = (iotaA1 p Fq k FK).symm (φ (iotaA1 p Fq k FK z)) := rfl

theorem iotaA1_symm_alg (a : Fq[X]) :
    (iotaA1 p Fq k FK).symm (algebraMap Fq[X] (maxUnram Fq[X] (RatFunc Fq)) a) =
      algebraMap FK (maxUnram k[X] FK) (algebraMap k[X] FK (map (algebraMap Fq k) a)) := by
  rw [RingEquiv.symm_apply_eq]
  apply Subtype.ext
  rw [iotaA1_algebraMap]
  letI := algPK Fq k; letI := algPF Fq k FK; letI := algRF Fq k FK
  haveI := tower_PRF Fq k FK; haveI := isAlgebraic_A1 Fq k FK p
  have h1 : algebraMap k[X] FK (map (algebraMap Fq k) a) =
      algebraMap (RatFunc Fq) FK (algebraMap Fq[X] (RatFunc Fq) a) :=
    (IsFractionRing.lift_algebraMap (injective_PF Fq k FK) a).symm
  rw [h1]
  show _ = (phiFK (RatFunc Fq) FK) (algebraMap (RatFunc Fq) FK _)
  rw [AlgHom.commutes]
  exact IsScalarTower.algebraMap_apply Fq[X] (RatFunc Fq) (AlgebraicClosure (RatFunc Fq)) a

end RamanujanPetersson.EtArithB1

end


end


