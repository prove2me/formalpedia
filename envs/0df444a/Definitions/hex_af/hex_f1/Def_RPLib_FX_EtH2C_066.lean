-- Prove2me | Definitions.hex_af.hex_f1.Def_RPLib_FX_EtH2C_066
-- name    : RPLib_FX_EtH2C_066
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-09T13:16:31.236507+00:00
-- url     : https://prove2.me/theorems/aff10e72-08c9-5d52-836f-142ca16892bd
-- title:
--   H^2_c on the affine line as coinvariants of the generic stalk, library file 066
-- statement:
--   File 066 of the library for $H^2_c$ of a lisse sheaf on the affine line as coinvariants of the generic stalk: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtPi1Geo_Asm1`: S4-EtPi1Geo, part (2): the prime at `∞` for `A¹`
--   * `S4.Def_RP_EtH2C_TmI`: S4-EtH2-C phase T (TmI): a tame character of order `N` on `I_∞ ⊆ π₁(A¹)`
--
--   **Formalization note.** One file of a library formalizing the isomorphism $H^2_c(\mathbb{A}^1_k, G) \cong (G_{\bar\eta})_{\pi_1}$ for an arithmetic lisse étale sheaf $G$ of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`; `IsLisse`) on the affine line over an algebraically closed field $k$ algebraic over a finite field, $\Lambda$ finite with $\ell^m \Lambda = 0$, $\ell \neq p$: compact supports through the chart $\mathbb{A}^1_k \subset \mathbb{P}^1_k$ ($H^n_c = \operatorname{Ext}^n(\Lambda_{\mathbb{P}^1}, j_! G)$), excision and Leray sequences, Kummer theory and inertia at the boundary, the canonical quotient of $G$ onto the constant sheaf on the coinvariants of the generic stalk, and the trace $H^2_c(\mathbb{A}^1_k, \Lambda) \cong \Lambda$. It builds on `RPLib_F2_*`, `RPLib_FX_GOSC_*`, `RPLib_FX_EtArtinVan_*` and `RPLib_FX_EtH2W_*`. The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   M. Artin, A. Grothendieck, J.-L. Verdier, SGA 4, Exposé IX (constructible sheaves), Exposé X (cohomological dimension of curves) and Exposé XVIII (the trace map), Lecture Notes in Math. 305, Springer (1973); P. Deligne, SGA 4 1/2, [Rapport]; N. Katz, Gauss Sums, Kloosterman Sums, and Monodromy Groups, Chapter 2

import Mathlib
import Definitions.hex_28.hex_2a.Def_RPLib_FX_EtH2C_065

/-!
# H^2_c on the affine line as coinvariants of the generic stalk, library file 066

Declarations of the formalization of H^2_c(A^1_k, G) = (G_η̄)_{π₁} for arithmetic lisse étale sheaves
G of Λ-modules on the affine line over an algebraically closed field k algebraic over a finite field
(Λ finite, l^m Λ = 0, l ≠ p): compact supports through the chart of P^1, Leray and excision sequences,
Kummer theory and inertia at the boundary, the canonical quotient to the constant sheaf on the
coinvariants and the trace H^2_c(A^1, Λ) ≃ Λ, re-hosted declaration by declaration from the library
modules below, on top of RPLib_F2_*, RPLib_FX_GOSC_*, RPLib_FX_EtArtinVan_* and RPLib_FX_EtH2W_*.
Each module contributes the declarations assigned to this file, copied verbatim with the module's own
`namespace` / `open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_EtPi1Geo_Asm1`: S4-EtPi1Geo, part (2): the prime at `∞` for `A¹`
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

/-- **The boundary prime of `𝔽_q(T)` at `∞` for `A¹`.** -/
def primeA1 : Ideal (BInf Fq) :=
  primeP1 FK (chartA1 k) Fq (iotaR p Fq k FK) (hgenA p Fq k FK) (hevA p Fq k FK)

theorem isBdryPrime_primeA1 : IsBdryPrime (Rfin Fq (RatFunc Fq)) (RatFunc Fq) (Rinf Fq (RatFunc Fq))
    (primeA1 p Fq k FK) :=
  isBdryPrime_primeP1 FK (chartA1 k) Fq _ _ _

set_option synthInstance.maxHeartbeats 400000 in
/-- **`I_∞` for `A¹`**: `σ ∈ inertP1 FK (chartA1 k) ∞ ↔ rA1 σ ∈ I(primeA1)`. -/
theorem mem_inertP1_A1_iff (σ : Pi1 k[X] FK) :
    σ ∈ inertP1 FK (chartA1 k) (P1.infPt k) ↔ rA1 p Fq k FK σ ∈ inertiaP (primeA1 p Fq k FK) :=
  mem_inertP1_inf_iff FK (chartA1 k) Fq (iotaR p Fq k FK) (hgenA p Fq k FK) (hevA p Fq k FK)
    (hrA1 p Fq k FK) σ

end Asm1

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

include p in
set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 800000 in
/-- **A tame character of order `N` on `I_∞`.** -/
theorem exists_tameChar_inertP1 {N : ℕ} [NeZero N] (hN : ((N : ℕ) : RatFunc Fq) ≠ 0) :
    ∃ θ : inertP1 FK (chartA1 k) (P1.infPt k) →* Multiplicative (ZMod N),
      Function.Surjective θ ∧ IsLocallyConstant θ := by
  have : CharP (RatFunc Fq) p := charP_RF Fq p
  obtain ⟨e', -, hq⟩ := FiniteField.card Fq p
  have he : 0 < (e' : ℕ) := e'.pos
  have hQ : IsBdryPrime (Rfin Fq (RatFunc Fq)) (RatFunc Fq) (Rinf Fq (RatFunc Fq))
      (primeA1 p Fq k FK) := isBdryPrime_primeA1 p Fq k FK
  have : (primeA1 p Fq k FK).IsPrime := hQ.1
  have : Ring.HasFiniteQuotients (Rinf Fq (RatFunc Fq)) :=
    Residue.hasFiniteQuotients_of_finiteQuot (S := Rinf Fq (RatFunc Fq))
  obtain ⟨ζ, hζ, hζg⟩ := exists_zeta_geo (F := RatFunc Fq) hq he hN
  have hζI : ∀ σ ∈ (primeA1 p Fq k FK).inertia (Pi1 (Rfin Fq (RatFunc Fq)) (RatFunc Fq)), σ ζ = ζ := fun σ hσ =>
    hζg σ (Kummer.inertia_le_pi1geo (hP := hQ.1) he hq hσ)
  have hne : (primeA1 p Fq k FK).comap (algebraMap (Rinf Fq (RatFunc Fq))
      (proChart (Rfin Fq (RatFunc Fq)) (RatFunc Fq) (Rinf Fq (RatFunc Fq)))) ≠ ⊥ := by
    obtain ⟨z, hz, hz0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hQ.2
    exact Ideal.comap_ne_bot_of_integral_mem hz0 hz (Algebra.IsIntegral.isIntegral z)
  let x : HeightOneSpectrum (Rinf Fq (RatFunc Fq)) :=
    ⟨(primeA1 p Fq k FK).comap (algebraMap (Rinf Fq (RatFunc Fq))
      (proChart (Rfin Fq (RatFunc Fq)) (RatFunc Fq) (Rinf Fq (RatFunc Fq)))), Ideal.IsPrime.comap _, hne⟩
  have ha := JacComplete.one_lt_placeVal_inr_x (K := Fq) (F := RatFunc Fq) x
  obtain ⟨θ, σ₀, hθc, hθm, hθ1, -, -⟩ := tame_inertia hQ (isUnit_cast_Rfin hN) (isUnit_cast_Rinf hN) hζ hζI x rfl
    (a := (⟨algebraMap Fq[X] (RatFunc Fq) X, isIntegral_algebraMap⟩ : Rfin Fq (RatFunc Fq))) ha
  let θr : inertP1 FK (chartA1 k) (P1.infPt k) → ZMod N := fun τ =>
    θ ⟨rA1 p Fq k FK τ, by exact (mem_inertP1_A1_iff p Fq k FK τ).1 τ.2⟩
  have hθ0 : θ 1 = 0 := by
    have h := hθm 1 1
    rw [mul_one] at h
    exact (add_eq_left.1 h.symm)
  have hθr1 : θr 1 = 0 := by
    show θ ⟨rA1 p Fq k FK 1, _⟩ = 0
    convert hθ0 using 2
    exact Subtype.ext (rA1_one p Fq k FK)
  have hθrm : ∀ a b, θr (a * b) = θr a + θr b := fun a b => by
    show θ ⟨rA1 p Fq k FK (a * b), _⟩ = θ ⟨rA1 p Fq k FK a, _⟩ + θ ⟨rA1 p Fq k FK b, _⟩
    convert hθm ⟨rA1 p Fq k FK a, by exact (mem_inertP1_A1_iff p Fq k FK a).1 a.2⟩
      ⟨rA1 p Fq k FK b, by exact (mem_inertP1_A1_iff p Fq k FK b).1 b.2⟩ using 2
    exact Subtype.ext (rA1_mul p Fq k FK a b)
  let θ' : inertP1 FK (chartA1 k) (P1.infPt k) →* Multiplicative (ZMod N) :=
    { toFun := fun τ => Multiplicative.ofAdd (θr τ)
      map_one' := by rw [hθr1, ofAdd_zero]
      map_mul' := fun a b => by rw [hθrm, ofAdd_add] }
  refine ⟨θ', ?_, ?_⟩
  · -- surjective: a preimage of `σ₀` under `rA1`
    have hσ₀g : (σ₀ : Pi1 (Rfin Fq (RatFunc Fq)) (RatFunc Fq)) ∈ pi1geo (Rfin Fq (RatFunc Fq)) (RatFunc Fq)
        (Fintype.card Fq) := inertia_le_geo_S3 hq he hQ σ₀.2
    obtain ⟨τ, hτ⟩ := (cmpR p Fq k FK).surjective ⟨_, hσ₀g⟩
    have hτr : rA1 p Fq k FK τ = σ₀ := by
      rw [← coe_cmpR p Fq k FK, hτ]
    have hτI : τ ∈ inertP1 FK (chartA1 k) (P1.infPt k) := by
      rw [mem_inertP1_A1_iff p Fq k FK, hτr]
      exact σ₀.2
    have hθτ : θ' ⟨τ, hτI⟩ = Multiplicative.ofAdd 1 := by
      show Multiplicative.ofAdd (θ ⟨rA1 p Fq k FK τ, _⟩) = _
      congr 1
      convert hθ1 using 2
      exact Subtype.ext hτr
    intro z
    refine ⟨⟨τ, hτI⟩ ^ (Multiplicative.toAdd z).val, ?_⟩
    rw [map_pow, hθτ, ← ofAdd_nsmul, nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val, ofAdd_toAdd]
  · have hθrc : IsLocallyConstant θr :=
      hθc.comp_continuous (((continuous_rA1 p Fq k FK).comp continuous_subtype_val).subtype_mk _)
    show IsLocallyConstant (fun τ => Multiplicative.ofAdd (θr τ))
    exact hθrc.comp Multiplicative.ofAdd

end RamanujanPetersson.EtH2C
end

end


