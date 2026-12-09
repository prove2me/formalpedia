-- Prove2me | Definitions.hex_e7.hex_65.Def_RPLib_FX_EtH2C_064
-- name    : RPLib_FX_EtH2C_064
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-09T13:12:28.519638+00:00
-- url     : https://prove2.me/theorems/e76547af-7dd5-56c5-9367-d6b66eb977d9
-- title:
--   H^2_c on the affine line as coinvariants of the generic stalk, library file 064
-- statement:
--   File 064 of the library for $H^2_c$ of a lisse sheaf on the affine line as coinvariants of the generic stalk: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtPi1Geo_InstA1`: S4-EtPi1Geo, G6 (InstA1): `cmp` for `A¹`: `π₁(k[X], FK) ≃ₜ* π₁^geo(𝔽_q[X], 𝔽_q(X))`
--   * `S4.Def_RP_EtPi1Geo_Asm1`: S4-EtPi1Geo, part (2): the prime at `∞` for `A¹`
--   * `S4.Def_RP_EtPi1Geo_Asm2`: S4-EtPi1Geo, part (2): the transport data for `A¹` at `∞`
--   * `S4.Def_RP_EtH2C_TmI`: S4-EtH2-C phase T (TmI): a tame character of order `N` on `I_∞ ⊆ π₁(A¹)`
--   * `S4.Def_RP_EtPi1Geo_Asm3`: S4-EtPi1Geo, part (2), A5-CMP for `A¹`: `H⁰`, `H¹_c`, `H²_c` of `ρ ∘ cmp` versus the curve cohomology
--
--   **Formalization note.** One file of a library formalizing the isomorphism $H^2_c(\mathbb{A}^1_k, G) \cong (G_{\bar\eta})_{\pi_1}$ for an arithmetic lisse étale sheaf $G$ of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`; `IsLisse`) on the affine line over an algebraically closed field $k$ algebraic over a finite field, $\Lambda$ finite with $\ell^m \Lambda = 0$, $\ell \neq p$: compact supports through the chart $\mathbb{A}^1_k \subset \mathbb{P}^1_k$ ($H^n_c = \operatorname{Ext}^n(\Lambda_{\mathbb{P}^1}, j_! G)$), excision and Leray sequences, Kummer theory and inertia at the boundary, the canonical quotient of $G$ onto the constant sheaf on the coinvariants of the generic stalk, and the trace $H^2_c(\mathbb{A}^1_k, \Lambda) \cong \Lambda$. It builds on `RPLib_F2_*`, `RPLib_FX_GOSC_*`, `RPLib_FX_EtArtinVan_*` and `RPLib_FX_EtH2W_*`. The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   M. Artin, A. Grothendieck, J.-L. Verdier, SGA 4, Exposé IX (constructible sheaves), Exposé X (cohomological dimension of curves) and Exposé XVIII (the trace map), Lecture Notes in Math. 305, Springer (1973); P. Deligne, SGA 4 1/2, [Rapport]; N. Katz, Gauss Sums, Kloosterman Sums, and Monodromy Groups, Chapter 2

import Mathlib
import Definitions.hex_8e.hex_3a.Def_RPLib_FX_EtH2C_063

/-!
# H^2_c on the affine line as coinvariants of the generic stalk, library file 064

Declarations of the formalization of H^2_c(A^1_k, G) = (G_η̄)_{π₁} for arithmetic lisse étale sheaves
G of Λ-modules on the affine line over an algebraically closed field k algebraic over a finite field
(Λ finite, l^m Λ = 0, l ≠ p): compact supports through the chart of P^1, Leray and excision sequences,
Kummer theory and inertia at the boundary, the canonical quotient to the constant sheaf on the
coinvariants and the trace H^2_c(A^1, Λ) ≃ Λ, re-hosted declaration by declaration from the library
modules below, on top of RPLib_F2_*, RPLib_FX_GOSC_*, RPLib_FX_EtArtinVan_* and RPLib_FX_EtH2W_*.
Each module contributes the declarations assigned to this file, copied verbatim with the module's own
`namespace` / `open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_EtPi1Geo_InstA1`: S4-EtPi1Geo, G6 (InstA1): `cmp` for `A¹`: `π₁(k[X], FK) ≃ₜ* π₁^geo(𝔽_q[X], 𝔽_q(X))`
* `S4.Def_RP_EtPi1Geo_Asm1`: S4-EtPi1Geo, part (2): the prime at `∞` for `A¹`
* `S4.Def_RP_EtPi1Geo_Asm2`: S4-EtPi1Geo, part (2): the transport data for `A¹` at `∞`
* `S4.Def_RP_EtH2C_TmI`: S4-EtH2-C phase T (TmI): a tame character of order `N` on `I_∞ ⊆ π₁(A¹)`
* `S4.Def_RP_EtPi1Geo_Asm3`: S4-EtPi1Geo, part (2), A5-CMP for `A¹`: `H⁰`, `H¹_c`, `H²_c` of `ρ ∘ cmp` versus the curve cohomology
-/

set_option autoImplicit false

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

omit [IsAlgClosed k] in
/-- `ι` sends the constant `c : k` to `kA1 c`. -/
theorem iotaA1_C (c : k) :
    (iotaA1 p Fq k FK (algebraMap FK (maxUnram k[X] FK) (algebraMap k[X] FK (C c))) :
      AlgebraicClosure (RatFunc Fq)) = kA1 p Fq k FK c :=
  iotaA1_algebraMap p Fq k FK _

omit [IsAlgClosed k] in
/-- `kA1` lands in the constants. -/
theorem kA1_isConst (c : k) : IsConst p (kA1 p Fq k FK c) :=
  (isConst_A1 Fq k p c).map (kA1 p Fq k FK)

end CmpA1

end

end EtPi1Geo
end RamanujanPetersson


end

-- ===== S4.Def_RP_EtPi1Geo_Asm1 =====
section

/-!
# S4-EtPi1Geo, part (2): the prime at `∞` for `A¹`

The concrete field identification **`iotaR : maxUnram k[X] FK ≃+* maxUnram R_fin 𝔽_q(T)`** (`iotaA1`
followed by `maxUnram 𝔽_q[X] = maxUnram R_fin`), the matching **`rA1 σ = pi1Congr (cmpA1 σ)`** with
`hrA1 : iotaR (σ y) = rA1 σ (iotaR y)`, the chart hypotheses `hevA` (`s ↦ s(1/T)`) and `hgenA`, and the
resulting boundary prime **`primeA1`** of `𝔽_q(T)` with **`mem_inertP1_A1_iff`**:
`σ ∈ inertP1 FK (chartA1 k) ∞ ↔ rA1 σ ∈ I(primeA1)`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory

noncomputable section

namespace RamanujanPetersson.EtPi1Geo

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtCompact.Inert
  RamanujanPetersson.EtCompact.GenFld RamanujanPetersson.Lefschetz Polynomial CurveCoh Places

section Asm1

variable (p : ℕ) [Fact p.Prime] (Fq k FK : Type) [Field Fq] [Fintype Fq] [CharP Fq p] [DecidableEq (RatFunc Fq)]
  [Field k] [IsAlgClosed k] [Algebra Fq k] [Algebra.IsAlgebraic Fq k] [Field FK] [Algebra k[X] FK]
  [IsFractionRing k[X] FK]

theorem iotaR_apply (x : maxUnram k[X] FK) :
    iotaR p Fq k FK x = ⟨iota0 p Fq k FK x, mem_iotaR p Fq k FK x⟩ := rfl

theorem coe_iotaR (x : maxUnram k[X] FK) :
    ((iotaR p Fq k FK x : MF Fq) : AlgebraicClosure (RatFunc Fq)) = (iotaA1 p Fq k FK x : _) := by
  rw [iotaR_apply, Subtype.coe_mk, iota0_apply]

theorem iotaR_eq (x : maxUnram k[X] FK) :
    iotaR p Fq k FK x = IntermediateField.equivOfEq (hU Fq) (iotaA1 p Fq k FK x) := by
  apply Subtype.ext
  rw [coe_iotaR, IntermediateField.equivOfEq_apply, Subtype.coe_mk]

/-- **The matching of Galois groups**: `rA1 σ = pi1Congr (cmpA1 σ)`. -/
def rA1 (σ : Pi1 k[X] FK) : Pi1 (Rfin Fq (RatFunc Fq)) (RatFunc Fq) :=
  pi1Congr (hU Fq) (cmpA1 p Fq k FK σ)

theorem hevA_hom : (((algebraMap (maxUnram Fq[X] (RatFunc Fq)) (AlgebraicClosure (RatFunc Fq))).comp
      (iotaA1 p Fq k FK).toRingHom).comp (chartM FK (chartA1 k))).comp (mapRingHom (algebraMap Fq k)) =
    (algebraMap (RatFunc Fq) (AlgebraicClosure (RatFunc Fq))).comp (evI Fq) := by
  refine Polynomial.ringHom_ext (fun a => ?_) ?_
  · rw [RingHom.comp_apply, RingHom.comp_apply, RingHom.comp_apply, coe_mapRingHom, Polynomial.map_C,
      IntermediateField.algebraMap_apply, chartM_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom,
      fracIso_symm_iotaP1_C, iotaA1_algebraMap, ← Polynomial.map_C, phiA1_map, RingHom.comp_apply, evI_apply,
      eval₂_C, ← Polynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply Fq Fq[X] (RatFunc Fq)]
  · rw [RingHom.comp_apply, RingHom.comp_apply, RingHom.comp_apply, coe_mapRingHom, Polynomial.map_X,
      IntermediateField.algebraMap_apply, chartM_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom,
      fracIso_symm_iotaP1_X, iotaA1_algebraMap, map_inv₀, ← Polynomial.map_X (algebraMap Fq k), phiA1_map,
      RatFunc.algebraMap_X, RingHom.comp_apply, evI_apply, eval₂_X, map_inv₀]

end Asm1

end RamanujanPetersson.EtPi1Geo

end


end

-- ===== S4.Def_RP_EtPi1Geo_Asm2 =====
section

/-!
# S4-EtPi1Geo, part (2): the transport data for `A¹` at `∞`

**`cmpR : π₁(k[X], FK) ≃ₜ* π₁^geo(R_fin, 𝔽_q(T))`** (`cmpA1` and `geoCongr`), `phiG = subtype ∘ cmpR`
(`= rA1`), `eTop : ⊤ ≃ₜ* π₁^geo(R_fin)`, the boundary bijection **`bdA1 : Bd (chartA1 k) ≃ BdryS`** (one point
`∞` on each side), the inertia matching **`hI_A1`** (`inertP1 FK (chartA1 k) ∞` against `I(primeA1)` along
`phiG`) and the conjugation data **`gamInf`**, **`hJ_A1`** from `I(primeA1)` to the inertia family of `bdryInf`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory

open scoped Pointwise

noncomputable section

namespace RamanujanPetersson.EtPi1Geo

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtCompact.Inert
  RamanujanPetersson.EtCompact.RelDat RamanujanPetersson.Lefschetz RamanujanPetersson.CP4a Polynomial CurveCoh
  Places

section GenConj

end GenConj

section Asm2

variable (p : ℕ) [Fact p.Prime] (Fq k FK : Type) [Field Fq] [Fintype Fq] [CharP Fq p] [DecidableEq (RatFunc Fq)]
  [Field k] [IsAlgClosed k] [Algebra Fq k] [Algebra.IsAlgebraic Fq k] [Field FK] [Algebra k[X] FK]
  [IsFractionRing k[X] FK]

theorem phiG_apply (σ : Pi1 k[X] FK) : phiG p Fq k FK σ = rA1 p Fq k FK σ := rfl

theorem he_A1 (g : (⊤ : Subgroup (Pi1 k[X] FK))) :
    ((eTop p Fq k FK g : _) : Pi1 (Rfin Fq (RatFunc Fq)) (RatFunc Fq)) = phiG p Fq k FK g := rfl

end Asm2

end RamanujanPetersson.EtPi1Geo

end


end

-- ===== S4.Def_RP_EtH2C_TmI =====
section

/-!
# S4-EtH2-C phase T (TmI): a tame character of order `N` on `I_∞ ⊆ π₁(A¹)`

`TameInertia.tame_inertia` in the `𝔽_q`-model (`A = R_fin`, `R₀ = R_∞`, `Q = primeA1`), moved to the `K`-model
inertia `inertP1 FK (chartA1 k) ∞` along `rA1` (`= cmpR`, a homeomorphism onto `π₁^geo`, `mem_inertP1_A1_iff`):
* **`exists_tameChar_inertP1`**: for `N` prime to `p` there is a locally constant surjective
  `θ : inertP1 →* Multiplicative (ZMod N)`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory

noncomputable section

namespace RamanujanPetersson.EtH2C

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtCompact.Inert
  RamanujanPetersson.EtPi1Geo RamanujanPetersson.CP4a RamanujanPetersson.TameInertia
  RamanujanPetersson.Residue Polynomial CurveCoh Places IsDedekindDomain

variable (p : ℕ) [Fact p.Prime] (Fq k FK : Type) [Field Fq] [Fintype Fq] [CharP Fq p] [DecidableEq (RatFunc Fq)]
  [Field k] [IsAlgClosed k] [Algebra Fq k] [Algebra.IsAlgebraic Fq k] [Field FK] [Algebra k[X] FK]
  [IsFractionRing k[X] FK]

theorem rA1_mul (σ τ : Pi1 k[X] FK) : rA1 p Fq k FK (σ * τ) = rA1 p Fq k FK σ * rA1 p Fq k FK τ := by
  rw [← phiG_apply, ← phiG_apply, ← phiG_apply, map_mul]

theorem rA1_one : rA1 p Fq k FK 1 = 1 := by
  rw [← phiG_apply, map_one]

end RamanujanPetersson.EtH2C
end

end

-- ===== S4.Def_RP_EtPi1Geo_Asm3 =====
section

/-!
# S4-EtPi1Geo, part (2), A5-CMP for `A¹`: `H⁰`, `H¹_c`, `H²_c` of `ρ ∘ cmp` versus the curve cohomology

For every representation `ρ` of `π₁(R_fin, 𝔽_q(T))` over any commutative ring `Λ`:
* **`h0A1 ρ : H0 (ρ ∘ φ) ⊤ ≃ₗ[Λ] curveH0 q ρ`**,
* **`h1cA1 ρ : H1c (ρ ∘ φ) ⊤ (b ↦ inertP1 FK (chartA1 k) b) ≃ₗ[Λ] curveH1c q ρ (bdryInf 𝔽_q 𝔽_q(T))`**
  (transport along `cmpR` with the inertia at `∞` matched by `hI_A1`, then the conjugation `h1cConj` onto the
  inertia family of `bdryInf`),
* **`h2cA1 ρ : H2c (ρ ∘ φ) ⊤ ≃ₗ[Λ] curveH2c q ρ`**,
with `φ = phiG = subtype ∘ cmpR` and `q = #𝔽_q`; naturality in `ρ`: **`h0A1_mapH0`**, **`h1cA1_mapH1c`**, and
`h2cA1_mk`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory

noncomputable section

namespace RamanujanPetersson.EtPi1Geo

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtCompact.Inert
  RamanujanPetersson.EtCompact.RelDat RamanujanPetersson.Lefschetz RamanujanPetersson.CP4a Polynomial CurveCoh
  Places

section Asm3

variable (p : ℕ) [Fact p.Prime] (Fq k FK : Type) [Field Fq] [Fintype Fq] [CharP Fq p] [DecidableEq (RatFunc Fq)]
  [Field k] [IsAlgClosed k] [Algebra Fq k] [Algebra.IsAlgebraic Fq k] [Field FK] [Algebra k[X] FK]
  [IsFractionRing k[X] FK] {Λ : Type} [CommRing Λ] {M : Type} [AddCommGroup M] [Module Λ M]
  (ρ : Representation Λ (Pi1 (Rfin Fq (RatFunc Fq)) (RatFunc Fq)) M)

/-- **A5-CMP, `H⁰`**: `H⁰(π₁(k[X]), ρ ∘ φ) ≃ₗ[Λ] H⁰(U ⊗ 𝔽̄_q, ρ)`. -/
def h0A1 : H0 (ρ.comp (phiG p Fq k FK)) (⊤ : Subgroup (Pi1 k[X] FK)) ≃ₗ[Λ] curveH0 (Fintype.card Fq) ρ :=
  h0Tr ρ (phiG p Fq k FK) (eTop p Fq k FK) (he_A1 p Fq k FK)

/-- **A5-CMP, `H²_c`**: coinvariants of `ρ ∘ φ` under `⊤` are the curve `H²_c`. -/
def h2cA1 : H2c (ρ.comp (phiG p Fq k FK)) (⊤ : Subgroup (Pi1 k[X] FK)) ≃ₗ[Λ] curveH2c (Fintype.card Fq) ρ :=
  h2cTr ρ (phiG p Fq k FK) (eTop p Fq k FK) (he_A1 p Fq k FK)

end Asm3

end RamanujanPetersson.EtPi1Geo

end


end


