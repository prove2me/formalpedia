-- Prove2me | Definitions.hex_28.hex_2a.Def_RPLib_FX_EtH2C_065
-- name    : RPLib_FX_EtH2C_065
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-09T13:14:47.260316+00:00
-- url     : https://prove2.me/theorems/282a0173-58cb-5991-b303-91065bc9787b
-- title:
--   H^2_c on the affine line as coinvariants of the generic stalk, library file 065
-- statement:
--   File 065 of the library for $H^2_c$ of a lisse sheaf on the affine line as coinvariants of the generic stalk: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtPi1Geo_Asm1`: S4-EtPi1Geo, part (2): the prime at `∞` for `A¹`
--   * `S4.Def_RP_EtPi1Geo_Asm2`: S4-EtPi1Geo, part (2): the transport data for `A¹` at `∞`
--   * `S4.Def_RP_EtH2C_TmI`: S4-EtH2-C phase T (TmI): a tame character of order `N` on `I_∞ ⊆ π₁(A¹)`
--
--   **Formalization note.** One file of a library formalizing the isomorphism $H^2_c(\mathbb{A}^1_k, G) \cong (G_{\bar\eta})_{\pi_1}$ for an arithmetic lisse étale sheaf $G$ of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`; `IsLisse`) on the affine line over an algebraically closed field $k$ algebraic over a finite field, $\Lambda$ finite with $\ell^m \Lambda = 0$, $\ell \neq p$: compact supports through the chart $\mathbb{A}^1_k \subset \mathbb{P}^1_k$ ($H^n_c = \operatorname{Ext}^n(\Lambda_{\mathbb{P}^1}, j_! G)$), excision and Leray sequences, Kummer theory and inertia at the boundary, the canonical quotient of $G$ onto the constant sheaf on the coinvariants of the generic stalk, and the trace $H^2_c(\mathbb{A}^1_k, \Lambda) \cong \Lambda$. It builds on `RPLib_F2_*`, `RPLib_FX_GOSC_*`, `RPLib_FX_EtArtinVan_*` and `RPLib_FX_EtH2W_*`. The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   M. Artin, A. Grothendieck, J.-L. Verdier, SGA 4, Exposé IX (constructible sheaves), Exposé X (cohomological dimension of curves) and Exposé XVIII (the trace map), Lecture Notes in Math. 305, Springer (1973); P. Deligne, SGA 4 1/2, [Rapport]; N. Katz, Gauss Sums, Kloosterman Sums, and Monodromy Groups, Chapter 2

import Mathlib
import Definitions.hex_e7.hex_65.Def_RPLib_FX_EtH2C_064

/-!
# H^2_c on the affine line as coinvariants of the generic stalk, library file 065

Declarations of the formalization of H^2_c(A^1_k, G) = (G_η̄)_{π₁} for arithmetic lisse étale sheaves
G of Λ-modules on the affine line over an algebraically closed field k algebraic over a finite field
(Λ finite, l^m Λ = 0, l ≠ p): compact supports through the chart of P^1, Leray and excision sequences,
Kummer theory and inertia at the boundary, the canonical quotient to the constant sheaf on the
coinvariants and the trace H^2_c(A^1, Λ) ≃ Λ, re-hosted declaration by declaration from the library
modules below, on top of RPLib_F2_*, RPLib_FX_GOSC_*, RPLib_FX_EtArtinVan_* and RPLib_FX_EtH2W_*.
Each module contributes the declarations assigned to this file, copied verbatim with the module's own
`namespace` / `open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_EtPi1Geo_Asm1`: S4-EtPi1Geo, part (2): the prime at `∞` for `A¹`
* `S4.Def_RP_EtPi1Geo_Asm2`: S4-EtPi1Geo, part (2): the transport data for `A¹` at `∞`
* `S4.Def_RP_EtH2C_TmI`: S4-EtH2-C phase T (TmI): a tame character of order `N` on `I_∞ ⊆ π₁(A¹)`
-/

set_option autoImplicit false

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

theorem hrA1 (σ : Pi1 k[X] FK) (y : maxUnram k[X] FK) :
    iotaR p Fq k FK (σ y) = rA1 p Fq k FK σ (iotaR p Fq k FK y) := by
  rw [iotaR_eq, iotaR_eq, rA1, pi1Congr_apply, pi1CongrEquiv_conj, cmpA1_apply, RingEquiv.symm_apply_apply]

/-- **`hev` for `A¹`**: the chart algebra at `∞` is `s ↦ s(1/T)` on `𝔽_q[u]`. -/
theorem hevA (s : Fq[X]) : iotaR p Fq k FK (chartM FK (chartA1 k) (s.map (algebraMap Fq k))) =
    algebraMap (Rinf Fq (RatFunc Fq)) (MF Fq) (phiR Fq s) := by
  apply Subtype.ext
  rw [coe_iotaR, coe_algebraMap_phiR]
  have h := RingHom.congr_fun (hevA_hom p Fq k FK) s
  rw [RingHom.comp_apply, RingHom.comp_apply, RingHom.comp_apply, coe_mapRingHom, RingHom.comp_apply,
    IntermediateField.algebraMap_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom] at h
  exact h

/-- **`hgen` for `A¹`**: the chart algebra at `∞` lands in the `R_∞`-integral elements. -/
theorem hgenA (a : k[X]) : _root_.IsIntegral (Rinf Fq (RatFunc Fq)) (iotaR p Fq k FK (chartM FK (chartA1 k) a)) := by
  induction a using Polynomial.induction_on with
  | C c =>
    obtain ⟨n, hn, hc⟩ := kA1_isConst p Fq k FK c
    refine isIntegral_of_isConst p Fq hn (Subtype.ext ?_)
    rw [IntermediateField.coe_pow, coe_iotaR, chartM_apply, fracIso_symm_iotaP1_C, iotaA1_C, hc]
  | add P Q hP hQ => rw [map_add, map_add]; exact hP.add hQ
  | monomial n c h =>
    rw [pow_succ, ← mul_assoc, map_mul, map_mul]
    refine h.mul ?_
    have hX := hevA p Fq k FK X
    rw [Polynomial.map_X] at hX
    rw [hX]
    exact isIntegral_algebraMap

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

theorem coe_cmpR (σ : Pi1 k[X] FK) :
    ((cmpR p Fq k FK σ : _) : Pi1 (Rfin Fq (RatFunc Fq)) (RatFunc Fq)) = rA1 p Fq k FK σ := rfl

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

theorem continuous_rA1 : Continuous (rA1 p Fq k FK) := by
  have h : rA1 p Fq k FK = fun σ => ((cmpR p Fq k FK σ : pi1geo (Rfin Fq (RatFunc Fq)) (RatFunc Fq)
      (Fintype.card Fq)) : Pi1 (Rfin Fq (RatFunc Fq)) (RatFunc Fq)) :=
    funext fun σ => (coe_cmpR p Fq k FK σ).symm
  rw [h]
  exact continuous_subtype_val.comp (cmpR p Fq k FK).continuous

end RamanujanPetersson.EtH2C
end

end


