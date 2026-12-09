-- Prove2me | Definitions.hex_4f.hex_d2.Def_RPLib_FX_EtH2C_062
-- name    : RPLib_FX_EtH2C_062
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-09T13:05:39.113817+00:00
-- url     : https://prove2.me/theorems/4fd21af1-b509-5bc7-8256-92b152e434a1
-- title:
--   H^2_c on the affine line as coinvariants of the generic stalk, library file 062
-- statement:
--   File 062 of the library for $H^2_c$ of a lisse sheaf on the affine line as coinvariants of the generic stalk: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtPi1Geo_InstA1`: S4-EtPi1Geo, G6 (InstA1): `cmp` for `A¹`: `π₁(k[X], FK) ≃ₜ* π₁^geo(𝔽_q[X], 𝔽_q(X))`
--   * `S4.Def_RP_EtPi1Geo_Asm2`: S4-EtPi1Geo, part (2): the transport data for `A¹` at `∞`
--   * `S4.Def_RP_EtH2C_H1Q`: S4-EtH2-C (F8c): `H¹(U, G) / range resPush ≃ H¹ / H¹_par` in the `π₁` model
--   * `S4.Def_RP_EtH2C_IsoB`: S4-EtH2-C (S, part 5b): the canonical surjection `c_G : H²_c(A¹, G) ↠ (G_η̄)_{π₁}`
--
--   **Formalization note.** One file of a library formalizing the isomorphism $H^2_c(\mathbb{A}^1_k, G) \cong (G_{\bar\eta})_{\pi_1}$ for an arithmetic lisse étale sheaf $G$ of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`; `IsLisse`) on the affine line over an algebraically closed field $k$ algebraic over a finite field, $\Lambda$ finite with $\ell^m \Lambda = 0$, $\ell \neq p$: compact supports through the chart $\mathbb{A}^1_k \subset \mathbb{P}^1_k$ ($H^n_c = \operatorname{Ext}^n(\Lambda_{\mathbb{P}^1}, j_! G)$), excision and Leray sequences, Kummer theory and inertia at the boundary, the canonical quotient of $G$ onto the constant sheaf on the coinvariants of the generic stalk, and the trace $H^2_c(\mathbb{A}^1_k, \Lambda) \cong \Lambda$. It builds on `RPLib_F2_*`, `RPLib_FX_GOSC_*`, `RPLib_FX_EtArtinVan_*` and `RPLib_FX_EtH2W_*`. The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   M. Artin, A. Grothendieck, J.-L. Verdier, SGA 4, Exposé IX (constructible sheaves), Exposé X (cohomological dimension of curves) and Exposé XVIII (the trace map), Lecture Notes in Math. 305, Springer (1973); P. Deligne, SGA 4 1/2, [Rapport]; N. Katz, Gauss Sums, Kloosterman Sums, and Monodromy Groups, Chapter 2

import Mathlib
import Definitions.hex_19.hex_26.Def_RPLib_FX_EtH2C_061

/-!
# H^2_c on the affine line as coinvariants of the generic stalk, library file 062

Declarations of the formalization of H^2_c(A^1_k, G) = (G_η̄)_{π₁} for arithmetic lisse étale sheaves
G of Λ-modules on the affine line over an algebraically closed field k algebraic over a finite field
(Λ finite, l^m Λ = 0, l ≠ p): compact supports through the chart of P^1, Leray and excision sequences,
Kummer theory and inertia at the boundary, the canonical quotient to the constant sheaf on the
coinvariants and the trace H^2_c(A^1, Λ) ≃ Λ, re-hosted declaration by declaration from the library
modules below, on top of RPLib_F2_*, RPLib_FX_GOSC_*, RPLib_FX_EtArtinVan_* and RPLib_FX_EtH2W_*.
Each module contributes the declarations assigned to this file, copied verbatim with the module's own
`namespace` / `open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_EtPi1Geo_InstA1`: S4-EtPi1Geo, G6 (InstA1): `cmp` for `A¹`: `π₁(k[X], FK) ≃ₜ* π₁^geo(𝔽_q[X], 𝔽_q(X))`
* `S4.Def_RP_EtPi1Geo_Asm2`: S4-EtPi1Geo, part (2): the transport data for `A¹` at `∞`
* `S4.Def_RP_EtH2C_H1Q`: S4-EtH2-C (F8c): `H¹(U, G) / range resPush ≃ H¹ / H¹_par` in the `π₁` model
* `S4.Def_RP_EtH2C_IsoB`: S4-EtH2-C (S, part 5b): the canonical surjection `c_G : H²_c(A¹, G) ↠ (G_η̄)_{π₁}`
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

end CmpA1

end

end EtPi1Geo
end RamanujanPetersson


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

/-- **PI1-CMP for `A¹` at the `R_fin` level**: `π₁(k[X], FK) ≃ₜ* π₁^geo(R_fin, 𝔽_q(T))`. -/
def cmpR : Pi1 k[X] FK ≃ₜ* pi1geo (Rfin Fq (RatFunc Fq)) (RatFunc Fq) (Fintype.card Fq) :=
  (cmpA1 p Fq k FK).trans (geoCongr Fq)

end Asm2

end RamanujanPetersson.EtPi1Geo

end


end

-- ===== S4.Def_RP_EtH2C_H1Q =====
section

/-!
# S4-EtH2-C (F8c): `H¹(U, G) / range resPush ≃ H¹ / H¹_par` in the `π₁` model

`h1Equiv` carries the image of `resPush : H¹(P¹, j_* G) → H¹(U, G)` onto `H¹_par` (`h1ParEquiv_apply`), so
**`card_H1_quot`**: `|H¹(U, G) / range resPush| = |H¹(π₁, G_η̄) / H¹_par|`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits Abelian

noncomputable section

namespace RamanujanPetersson.EtH2C

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtCompact.ParExt

variable {k : Type} [Field k] [IsAlgClosed k] {Λ : Type} [CommRing Λ] {A : Type} [CommRing A] [IsDomain A]
  (j : Spec (CommRingCat.of A) ⟶ P1 k) [IsOpenImmersion j]
  (K : Type) [Field K] [Algebra A K] [IsFractionRing A K] [IsIntegrallyClosed A] [IsNoetherianRing A]
  {G : EtSh Λ (Spec (CommRingCat.of A))} (hG : IsLisse Λ G)

/-- **F8c**: `|H¹(U, G) / range resPush| = |H¹ / H¹_par|`. -/
theorem card_H1_quot :
    Nat.card (H Λ G 1 ⧸ (ParInj.resPush j G).range) =
      Nat.card (CurveCoh.H1 (EssSurj.fibRep A K G hG) ⊤ ⧸ CurveCoh.H1par (EssSurj.fibRep A K G hG) ⊤
        (fun s : {s : P1 k // s ∉ Set.range j} => Inert.inertP1 K j s.1)) :=
  Nat.card_congr (QuotientAddGroup.congr _ _ (h1Equiv A K hG) (map_range_resPush j K hG)).toEquiv

end RamanujanPetersson.EtH2C

end

end

-- ===== S4.Def_RP_EtH2C_IsoB =====
section

/-!
# S4-EtH2-C (S, part 5b): the canonical surjection `c_G : H²_c(A¹, G) ↠ (G_η̄)_{π₁}`

`H²_c(A¹, q_G)` is onto (`q_G` epi, `H³_c = 0`); `cG` composes it with `hc2Equiv` and the Eilenberg-Watts
identification `HcFun.iotaEquiv` (trace `trA1`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits Polynomial

noncomputable section

namespace RamanujanPetersson.EtH2C

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtArithA

section Geo

variable (k : Type) [Field k] [IsAlgClosed k] (FK : Type) [Field FK] [Algebra k[X] FK]
  [IsFractionRing k[X] FK] {Λ : Type} [CommRing Λ]

variable [Finite Λ]

/-- **The canonical map `c_G : H²_c(A¹, G) → N_G = (G_η̄)_{π₁}`**. -/
def cG (G : EtSh Λ (A1 k)) (hG : IsLisse Λ G) {l m : ℕ} [Fact l.Prime] (hl : (l : k) ≠ 0) (hm : 0 < m)
    (hΛ : ((l ^ m : ℕ) : Λ) = 0) : (A1.cpt k).Hc Λ Set.univ G 2 →ₗ[Λ] coinvG k FK G hG :=
  haveI := finite_coinvG k FK G hG
  (HcFun.iotaEquiv (hc2Fun k (h3_A1 k hl hΛ)) (trA1 k hl hm hΛ) (coinvG k FK G hG)).symm.toLinearMap ∘ₗ
    ((hc2Equiv k (h3_A1 k hl hΛ) (coinvG k FK G hG)).symm.toLinearMap ∘ₗ hcMapUL (A1.cpt k) (qG k FK G hG) 2)

theorem cG_surjective (G : EtSh Λ (A1 k)) (hG : IsLisse Λ G) {l m : ℕ} [Fact l.Prime] (hl : (l : k) ≠ 0)
    (hm : 0 < m) (hΛ : ((l ^ m : ℕ) : Λ) = 0) : Function.Surjective (cG k FK G hG hl hm hΛ) := by
  have h1 : Function.Surjective (hcMapUL (A1.cpt k) (qG k FK G hG) 2) := fun y => by
    obtain ⟨x, hx⟩ := hcMapU_qG_surjective k FK G hG hl hΛ y
    exact ⟨x, by rw [hcMapUL_apply]; exact hx⟩
  have := finite_coinvG k FK G hG
  exact (HcFun.iotaEquiv (hc2Fun k (h3_A1 k hl hΛ)) (trA1 k hl hm hΛ) (coinvG k FK G hG)).symm.surjective.comp
    ((hc2Equiv k (h3_A1 k hl hΛ) (coinvG k FK G hG)).symm.surjective.comp h1)

end Geo

end RamanujanPetersson.EtH2C

end

end


