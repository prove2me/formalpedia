-- Prove2me | Definitions.hex_8e.hex_3a.Def_RPLib_FX_EtH2C_063
-- name    : RPLib_FX_EtH2C_063
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-09T13:07:27.01841+00:00
-- url     : https://prove2.me/theorems/8e3a8af6-ec03-57af-bfe0-9f703559dcda
-- title:
--   H^2_c on the affine line as coinvariants of the generic stalk, library file 063
-- statement:
--   File 063 of the library for $H^2_c$ of a lisse sheaf on the affine line as coinvariants of the generic stalk: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtPi1Geo_InstA1`: S4-EtPi1Geo, G6 (InstA1): `cmp` for `A¹`: `π₁(k[X], FK) ≃ₜ* π₁^geo(𝔽_q[X], 𝔽_q(X))`
--   * `S4.Def_RP_EtPi1Geo_Asm1`: S4-EtPi1Geo, part (2): the prime at `∞` for `A¹`
--   * `S4.Def_RP_EtPi1Geo_Asm2`: S4-EtPi1Geo, part (2): the transport data for `A¹` at `∞`
--
--   **Formalization note.** One file of a library formalizing the isomorphism $H^2_c(\mathbb{A}^1_k, G) \cong (G_{\bar\eta})_{\pi_1}$ for an arithmetic lisse étale sheaf $G$ of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`; `IsLisse`) on the affine line over an algebraically closed field $k$ algebraic over a finite field, $\Lambda$ finite with $\ell^m \Lambda = 0$, $\ell \neq p$: compact supports through the chart $\mathbb{A}^1_k \subset \mathbb{P}^1_k$ ($H^n_c = \operatorname{Ext}^n(\Lambda_{\mathbb{P}^1}, j_! G)$), excision and Leray sequences, Kummer theory and inertia at the boundary, the canonical quotient of $G$ onto the constant sheaf on the coinvariants of the generic stalk, and the trace $H^2_c(\mathbb{A}^1_k, \Lambda) \cong \Lambda$. It builds on `RPLib_F2_*`, `RPLib_FX_GOSC_*`, `RPLib_FX_EtArtinVan_*` and `RPLib_FX_EtH2W_*`. The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   M. Artin, A. Grothendieck, J.-L. Verdier, SGA 4, Exposé IX (constructible sheaves), Exposé X (cohomological dimension of curves) and Exposé XVIII (the trace map), Lecture Notes in Math. 305, Springer (1973); P. Deligne, SGA 4 1/2, [Rapport]; N. Katz, Gauss Sums, Kloosterman Sums, and Monodromy Groups, Chapter 2

import Mathlib
import Definitions.hex_4f.hex_d2.Def_RPLib_FX_EtH2C_062

/-!
# H^2_c on the affine line as coinvariants of the generic stalk, library file 063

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

/-- `k → 𝔽_q(X)‾`: the constants of `FK`, embedded by `phiA1`. -/
def kA1 : k →+* AlgebraicClosure (RatFunc Fq) := (phiA1 p Fq k FK).comp ((algebraMap k[X] FK).comp C)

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

/-- `iotaA1` into the algebraic closure (local use). -/
def iota0 : maxUnram k[X] FK →+* AlgebraicClosure (RatFunc Fq) :=
  (algebraMap (maxUnram Fq[X] (RatFunc Fq)) (AlgebraicClosure (RatFunc Fq))).comp (iotaA1 p Fq k FK).toRingHom

theorem iota0_apply (y : maxUnram k[X] FK) : iota0 p Fq k FK y = (iotaA1 p Fq k FK y : _) := by
  rw [iota0, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom,
    IntermediateField.algebraMap_apply]

theorem mem_iotaR (y : maxUnram k[X] FK) :
    iota0 p Fq k FK y ∈ maxUnram (Rfin Fq (RatFunc Fq)) (RatFunc Fq) := by
  rw [iota0_apply, ← hU Fq]; exact (iotaA1 p Fq k FK y).2

/-- **The field identification at the `R_fin` level**: `y ↦ iotaA1 y` into `K_U(R_fin) = K_U(𝔽_q[X])` (built
from values: `equivOfEq` composites hit kernel deterministic timeouts). -/
def iotaR : maxUnram k[X] FK ≃+* MF Fq where
  toFun y := ⟨iota0 p Fq k FK y, mem_iotaR p Fq k FK y⟩
  invFun x := (iotaA1 p Fq k FK).symm ⟨x, mem_iotaR_symm Fq x⟩
  left_inv y := by
    simp only [iota0_apply, Subtype.coe_eta, RingEquiv.symm_apply_apply]
  right_inv x := Subtype.ext (by rw [Subtype.coe_mk, iota0_apply, RingEquiv.apply_symm_apply, Subtype.coe_mk])
  map_mul' a b := Subtype.ext (map_mul (iota0 p Fq k FK) a b)
  map_add' a b := Subtype.ext (map_add (iota0 p Fq k FK) a b)

omit [IsAlgClosed k] [DecidableEq (RatFunc Fq)] in
theorem phiA1_map (P : Fq[X]) : phiA1 p Fq k FK (algebraMap k[X] FK (P.map (algebraMap Fq k))) =
    algebraMap (RatFunc Fq) (AlgebraicClosure (RatFunc Fq)) (algebraMap Fq[X] (RatFunc Fq) P) := by
  letI := algRF Fq k FK
  haveI := isAlgebraic_A1 Fq k FK p
  have h : algebraMap k[X] FK (P.map (algebraMap Fq k)) = algebraMap (RatFunc Fq) FK (algebraMap Fq[X] _ P) :=
    (IsFractionRing.lift_algebraMap (injective_PF Fq k FK) P).symm
  rw [h]
  exact (phiFK (RatFunc Fq) FK).commutes _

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

/-- `φ = subtype ∘ cmpR : π₁(k[X], FK) →* π₁(R_fin, 𝔽_q(T))`. -/
def phiG : Pi1 k[X] FK →* Pi1 (Rfin Fq (RatFunc Fq)) (RatFunc Fq) :=
  (pi1geo (Rfin Fq (RatFunc Fq)) (RatFunc Fq) (Fintype.card Fq)).subtype.comp
    (cmpR p Fq k FK).toMulEquiv.toMonoidHom

/-- `⊤ ≃ₜ* π₁^geo(R_fin, 𝔽_q(T))`, `g ↦ cmpR g`. -/
def eTop : (⊤ : Subgroup (Pi1 k[X] FK)) ≃ₜ* pi1geo (Rfin Fq (RatFunc Fq)) (RatFunc Fq) (Fintype.card Fq) where
  toFun g := cmpR p Fq k FK (g : Pi1 k[X] FK)
  invFun g := ⟨(cmpR p Fq k FK).symm g, Subgroup.mem_top _⟩
  left_inv g := Subtype.ext ((cmpR p Fq k FK).symm_apply_apply (g : Pi1 k[X] FK))
  right_inv g := (cmpR p Fq k FK).apply_symm_apply g
  map_mul' a b := map_mul (cmpR p Fq k FK) (a : Pi1 k[X] FK) b
  continuous_toFun := (cmpR p Fq k FK).continuous.comp continuous_subtype_val
  continuous_invFun := (cmpR p Fq k FK).symm.continuous.subtype_mk _

end Asm2

end RamanujanPetersson.EtPi1Geo

end


end


